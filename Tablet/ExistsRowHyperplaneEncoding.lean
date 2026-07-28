import Tablet.CoWeight
import Tablet.CoordinateRestriction
import Tablet.DualKernelIndependence
import Tablet.LinearRank
import Tablet.RowHyperplaneEncoding

-- [TABLET NODE: ExistsRowHyperplaneEncoding]
theorem ExistsRowHyperplaneEncoding
    (F : Type) [Field F] [Fintype F] (C : VectorFamily F) (r k : Nat)
    (hrank : LinearRank C = r)
    (hcols : ∀ x ∈ C.columns, CoWeight x = k)
    (hnonempty : C.columns.Nonempty) :
    Nonempty (RowHyperplaneEncoding C r k) := by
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
  let normal : Fin C.rowCount → Fin (LinearRank C) → F :=
    fun i j => (v j).1 i
  have hselected_normal (a b : Fin (LinearRank C)) :
      normal (selected a) b = if a = b then 1 else 0 := by
    change (v b).1 (selected a) = _
    calc
      (v b).1 (selected a) = T (v b) a := (hT_apply (v b) a).symm
      _ = e b a := congrFun (hv b) a
      _ = if a = b then 1 else 0 := rfl
  have hreconstruct
      (x : Fin C.rowCount → F) (hx : x ∈ C.columns)
      (i : Fin C.rowCount) :
      x i = ∑ j, normal i j * x (selected j) := by
    let xW : W := ⟨x, Submodule.subset_span hx⟩
    have h := congrArg (fun y : W => y.1 i) (hexpand xW)
    simpa [xW, normal, mul_comm] using h
  have hzero_card (x : Fin C.rowCount → F) :
      Set.ncard {i : Fin C.rowCount | x i = 0} = CoWeight x := by
    unfold CoWeight
    rw [← Set.ncard_coe_finset]
    congr 1
    ext i
    simp
  refine ⟨{
    selected := selected
    selected_injective := hselected_injective
    normal := normal
    selected_normal := hselected_normal
    reconstruct := hreconstruct
    projection_injective := ?_
    trivial_le := ?_
    zero_count := ?_
  }⟩
  · intro x y hxy
    apply Subtype.ext
    have hW :
        (⟨x.1, Submodule.subset_span x.2⟩ : W) =
          ⟨y.1, Submodule.subset_span y.2⟩ :=
      hprojection_injective hxy
    exact congrArg (fun z : W => z.1) hW
  · obtain ⟨x, hx⟩ := hnonempty
    calc
      Set.ncard {i : Fin C.rowCount | normal i = 0} ≤
          Set.ncard {i : Fin C.rowCount | x i = 0} := by
            apply Set.ncard_le_ncard
            · intro i hi
              change normal i = 0 at hi
              change x i = 0
              rw [hreconstruct x hx i]
              simp [hi]
            · exact Set.toFinite _
      _ = CoWeight x := hzero_card x
      _ = k := hcols x hx
  · intro x hx
    let A : Set (Fin C.rowCount) := {i | normal i = 0}
    let B : Set (Fin C.rowCount) :=
      {i | normal i ≠ 0 ∧
        ∑ j, normal i j * x (selected j) = 0}
    have hdisjoint : Disjoint A B := by
      rw [Set.disjoint_left]
      intro i hiA hiB
      exact hiB.1 hiA
    have hunion : A ∪ B = {i : Fin C.rowCount | x i = 0} := by
      ext i
      constructor
      · rintro (hiA | hiB)
        · change normal i = 0 at hiA
          change x i = 0
          rw [hreconstruct x hx i]
          simp [hiA]
        · change
            normal i ≠ 0 ∧
              ∑ j, normal i j * x (selected j) = 0 at hiB
          change x i = 0
          rw [hreconstruct x hx i]
          exact hiB.2
      · intro hxi
        change x i = 0 at hxi
        by_cases hi : normal i = 0
        · exact Or.inl hi
        · apply Or.inr
          refine ⟨hi, ?_⟩
          rw [← hreconstruct x hx i, hxi]
    change A.ncard + B.ncard = k
    rw [← Set.ncard_union_eq hdisjoint, hunion, hzero_card x, hcols x hx]
