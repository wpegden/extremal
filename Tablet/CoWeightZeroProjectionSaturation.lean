import Tablet.CoWeight
import Tablet.CoordinateRestriction
import Tablet.ExactCoWeightCount
import Tablet.FamilyRow
import Tablet.LinearRank

-- [TABLET NODE: CoWeightZeroProjectionSaturation]
theorem CoWeightZeroProjectionSaturation
    (F : Type) [Field F] [Fintype F] (r : Nat) (C : VectorFamily F)
    (hrank : LinearRank C = r)
    (hnonzero :
      ∀ (x : C.columns) (i : Fin C.rowCount), x.1 i ≠ 0)
    (hcard : C.columns.card = (Fintype.card F - 1) ^ r) :
    ∃ f : Fin r → Fin C.rowCount,
      Function.Injective f ∧
      LinearIndependent F (fun j => FamilyRow C (f j)) ∧
      (∀ i : Fin C.rowCount, ∃ coefficients : Fin r → F,
        FamilyRow C i =
          ∑ j : Fin r, coefficients j • FamilyRow C (f j)) ∧
      ∀ v : Fin r → F, (∀ j, v j ≠ 0) →
        ∃ x : C.columns, ∀ j, x.1 (f j) = v j := by
-- BODY
  classical
  subst r
  let W := Submodule.span F (C.columns : Set (Fin C.rowCount → F))
  obtain ⟨selected, hselected_injective, hprojection_injective⟩ :=
    CoordinateRestriction C
  let T : W →ₗ[F] (Fin (LinearRank C) → F) :=
    LinearMap.pi (fun j => (LinearMap.proj (selected j)).comp W.subtype)
  have hT_apply (x : W) (j : Fin (LinearRank C)) :
      T x j = x.1 (selected j) := by
    simp [T]
  have hT_injective : Function.Injective T := by
    intro x y hxy
    apply hprojection_injective
    funext j
    exact congrFun hxy j
  have hfinrank :
      Module.finrank F W =
        Module.finrank F (Fin (LinearRank C) → F) := by
    rw [Module.finrank_pi, Fintype.card_fin]
    rfl
  have hT_surjective : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mp
      hT_injective
  let e : Fin (LinearRank C) → Fin (LinearRank C) → F :=
    fun j a => if a = j then 1 else 0
  choose v hv using fun j => hT_surjective (e j)
  have hv_apply (j a : Fin (LinearRank C)) :
      (v j).1 (selected a) = e j a := by
    calc
      (v j).1 (selected a) = T (v j) a := (hT_apply (v j) a).symm
      _ = e j a := congrFun (hv j) a
  have hexpand (x : W) :
      x = ∑ j, x.1 (selected j) • v j := by
    apply hT_injective
    ext a
    simp [hT_apply, hv_apply, e]
  let coefficients : Fin C.rowCount → Fin (LinearRank C) → F :=
    fun i j => (v j).1 i
  have hreconstruct
      (x : Fin C.rowCount → F) (hx : x ∈ C.columns)
      (i : Fin C.rowCount) :
      x i = ∑ j, coefficients i j * x (selected j) := by
    let xW : W := ⟨x, Submodule.subset_span hx⟩
    have h := congrArg (fun y : W => y.1 i) (hexpand xW)
    simpa [xW, coefficients, mul_comm] using h
  have hrows_independent :
      LinearIndependent F (fun j => FamilyRow C (selected j)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hrelation j
    have hfunctional_zero
        (x : Fin C.rowCount → F)
        (hx : x ∈ Submodule.span F
          (C.columns : Set (Fin C.rowCount → F))) :
        ∑ a, g a * x (selected a) = 0 := by
      refine Submodule.span_induction (p := fun x _ =>
          ∑ a, g a * x (selected a) = 0) ?_ ?_ ?_ ?_ hx
      · intro x hx
        have hvalue := congrFun hrelation ⟨x, hx⟩
        simpa [FamilyRow] using hvalue
      · simp
      · intro x y hx hy hxzero hyzero
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib,
          hxzero, hyzero, add_zero]
      · intro a x hx hxzero
        calc
          (∑ b, g b * (a • x) (selected b)) =
              a * ∑ b, g b * x (selected b) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro b _
                simp only [Pi.smul_apply, smul_eq_mul]
                ring
          _ = 0 := by rw [hxzero, mul_zero]
    have hj := hfunctional_zero (v j).1 (v j).2
    simpa [hv_apply, e] using hj
  have hrows_span :
      ∀ i : Fin C.rowCount, ∃ rowCoefficients : Fin (LinearRank C) → F,
        FamilyRow C i =
          ∑ j, rowCoefficients j • FamilyRow C (selected j) := by
    intro i
    refine ⟨coefficients i, ?_⟩
    funext x
    simpa [FamilyRow] using hreconstruct x.1 x.2 i
  let project :
      (Fin C.rowCount → F) → (Fin (LinearRank C) → F) :=
    fun x j => x (selected j)
  let B : Finset (Fin (LinearRank C) → F) :=
    C.columns.image project
  have hproject_inj :
      Set.InjOn project (C.columns : Set (Fin C.rowCount → F)) := by
    intro x hx y hy hxy
    have hxspan :
        x ∈ Submodule.span F (C.columns : Set (Fin C.rowCount → F)) :=
      Submodule.subset_span hx
    have hyspan :
        y ∈ Submodule.span F (C.columns : Set (Fin C.rowCount → F)) :=
      Submodule.subset_span hy
    have hsub :
        (⟨x, hxspan⟩ : W) = ⟨y, hyspan⟩ := by
      apply hprojection_injective
      exact hxy
    exact congrArg Subtype.val hsub
  have hBcard : B.card = C.columns.card := by
    exact Finset.card_image_of_injOn hproject_inj
  have hBsubset :
      (B : Set (Fin (LinearRank C) → F)) ⊆
        {y | CoWeight y = 0} := by
    intro y hy
    rw [Finset.mem_coe] at hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    unfold CoWeight
    apply Finset.card_eq_zero.mpr
    ext j
    simp [project, hnonzero ⟨x, hx⟩ (selected j)]
  have hlayercard :
      Set.ncard {y : Fin (LinearRank C) → F | CoWeight y = 0} =
        (Fintype.card F - 1) ^ LinearRank C := by
    simpa using ExactCoWeightCount F (LinearRank C) 0
  have hBeq :
      (B : Set (Fin (LinearRank C) → F)) =
        {y | CoWeight y = 0} := by
    apply Set.eq_of_subset_of_ncard_le hBsubset
    rw [Set.ncard_coe_finset, hBcard, hcard, hlayercard]
  refine ⟨selected, hselected_injective, hrows_independent, hrows_span, ?_⟩
  intro y hy
  have hyweight : CoWeight y = 0 := by
    unfold CoWeight
    apply Finset.card_eq_zero.mpr
    ext j
    simp [hy j]
  have hyB : y ∈ B := by
    have : y ∈ ({z | CoWeight z = 0} :
        Set (Fin (LinearRank C) → F)) := hyweight
    rw [← hBeq] at this
    exact this
  rcases Finset.mem_image.mp hyB with ⟨x, hx, hxy⟩
  refine ⟨⟨x, hx⟩, ?_⟩
  intro j
  exact congrFun hxy j
