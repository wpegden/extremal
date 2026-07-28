import Tablet.FullProfileConstruction
import Tablet.FullProfileSpan
import Tablet.IsProfile
import Tablet.LabelProduct
import Tablet.ProfileMultinomial
import Tablet.SupportRestriction
import Tablet.SupportRows

-- [TABLET NODE: ExactProfileSaturation]
theorem ExactProfileSaturation
    {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (k : Fin s → Nat) (C : VectorFamily F)
    (hprofile : ∀ x ∈ C.columns, IsProfile L k x)
    (htotal : 0 < ∑ i, k i)
    (hfit : ∑ i, k i < (SupportRows C).card)
    (hcard :
      C.columns.card =
        ProfileMultinomial (SupportRows C).card k * LabelProduct L k)
    (hregime : s = 1 ∨ ∀ i, (L.labels i).card = 1) :
    (SupportRestriction C).columns =
        (FullProfileFamily L (SupportRows C).card k).columns ∧
      LinearRank C = LinearRank (SupportRestriction C) ∧
      (IsShiftedProfile L k →
        LinearRank C = (SupportRows C).card - 1) ∧
      (¬ IsShiftedProfile L k →
        LinearRank C = (SupportRows C).card) := by
-- BODY
  classical
  let e :
      {i : Fin C.rowCount // i ∈ SupportRows C} ≃
        Fin (SupportRows C).card :=
    (Fintype.equivFin {i : Fin C.rowCount // i ∈ SupportRows C}).trans
      (Equiv.cast (congrArg Fin (Fintype.card_coe (SupportRows C))))
  let restrict :
      (Fin C.rowCount → F) → (Fin (SupportRows C).card → F) :=
    fun x j => x (e.symm j).1
  have hzero_off_support (x : Fin C.rowCount → F)
      (hx : x ∈ C.columns) (p : Fin C.rowCount)
      (hp : p ∉ SupportRows C) : x p = 0 := by
    by_contra hxp
    apply hp
    simp only [SupportRows, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨x, hx, hxp⟩
  have hrestrict_inj :
      Set.InjOn restrict (C.columns : Set (Fin C.rowCount → F)) := by
    intro x hx y hy hxy
    funext p
    by_cases hp : p ∈ SupportRows C
    · have hcoord := congrFun hxy (e ⟨p, hp⟩)
      simpa [restrict] using hcoord
    · rw [hzero_off_support x hx p hp,
        hzero_off_support y hy p hp]
  have hrestriction_columns :
      (SupportRestriction C).columns = C.columns.image restrict := by
    rfl
  have hrestriction_card :
      (SupportRestriction C).columns.card = C.columns.card := by
    rw [hrestriction_columns]
    exact Finset.card_image_of_injOn hrestrict_inj
  have hrestricted_profile :
      ∀ y ∈ (SupportRestriction C).columns, IsProfile L k y := by
    intro y hy
    rw [hrestriction_columns] at hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    constructor
    · intro i
      have hcount :
          (Finset.univ.filter
              (fun j : Fin (SupportRows C).card =>
                restrict x j ∈ L.labels i)).card =
            (Finset.univ.filter
              (fun p : Fin C.rowCount => x p ∈ L.labels i)).card := by
        refine Finset.card_bij
          (fun j _ => (e.symm j).1) ?_ ?_ ?_
        · intro j hj
          rw [Finset.mem_filter] at hj ⊢
          exact ⟨Finset.mem_univ _, hj.2⟩
        · intro j₁ hj₁ j₂ hj₂ heq
          have hsub : e.symm j₁ = e.symm j₂ := Subtype.ext heq
          exact e.symm.injective hsub
        · intro p hp
          rw [Finset.mem_filter] at hp
          have hpne : x p ≠ 0 := by
            intro hzero
            exact L.zero_not_mem i (hzero ▸ hp.2)
          have hpSupport : p ∈ SupportRows C := by
            simp only [SupportRows, Finset.mem_filter, Finset.mem_univ,
              true_and]
            exact ⟨x, hx, hpne⟩
          refine ⟨e ⟨p, hpSupport⟩, ?_, ?_⟩
          · rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _,
              by simpa [restrict] using hp.2⟩
          · simp
      calc
        (Finset.univ.filter
            (fun j : Fin (SupportRows C).card =>
              restrict x j ∈ L.labels i)).card =
            (Finset.univ.filter
              (fun p : Fin C.rowCount => x p ∈ L.labels i)).card :=
          hcount
        _ = k i := (hprofile x hx).1 i
    · intro j
      exact (hprofile x hx).2 (e.symm j).1
  have hfull_mem {n : Nat} {x : Fin n → F}
      (hx : IsProfile L k x) :
      x ∈ (FullProfileFamily L n k).columns := by
    change x ∈
      (Fintype.piFinset fun _ : Fin n =>
        insert 0 (Finset.univ.biUnion fun i => L.labels i)).filter
          (fun x => IsProfile L k x)
    rw [Finset.mem_filter]
    refine ⟨?_, hx⟩
    rw [Fintype.mem_piFinset]
    intro p
    rcases hx.2 p with hzero | ⟨i, hi⟩
    · simp [hzero]
    · simp
      exact Or.inr ⟨i, hi⟩
  have hsubset :
      (SupportRestriction C).columns ⊆
        (FullProfileFamily L (SupportRows C).card k).columns := by
    intro y hy
    exact hfull_mem (hrestricted_profile y hy)
  have hsaturated :
      (SupportRestriction C).columns =
        (FullProfileFamily L (SupportRows C).card k).columns := by
    apply Finset.eq_of_subset_of_card_le hsubset
    calc
      (FullProfileFamily L (SupportRows C).card k).columns.card =
          ProfileMultinomial (SupportRows C).card k *
            LabelProduct L k :=
        (FullProfileConstruction L (SupportRows C).card k).1
      _ = C.columns.card := hcard.symm
      _ ≤ (SupportRestriction C).columns.card :=
        hrestriction_card.ge
  have himage_full :
      C.columns.image restrict =
        (FullProfileFamily L (SupportRows C).card k).columns :=
    hrestriction_columns.symm.trans hsaturated
  let rho :
      (Fin C.rowCount → F) →ₗ[F]
        (Fin (SupportRows C).card → F) :=
    { toFun := restrict
      map_add' := by
        intro x y
        funext j
        rfl
      map_smul' := by
        intro c x
        funext j
        rfl }
  let extend :
      (Fin (SupportRows C).card → F) →ₗ[F]
        (Fin C.rowCount → F) :=
    { toFun := fun y p =>
        if hp : p ∈ SupportRows C then y (e ⟨p, hp⟩) else 0
      map_add' := by
        intro x y
        funext p
        by_cases hp : p ∈ SupportRows C <;> simp [hp]
      map_smul' := by
        intro c x
        funext p
        by_cases hp : p ∈ SupportRows C <;> simp [hp] }
  let S1 : Submodule F (Fin C.rowCount → F) :=
    Submodule.span F (C.columns : Set (Fin C.rowCount → F))
  let S2 : Submodule F (Fin (SupportRows C).card → F) :=
    Submodule.span F
      (C.columns.image restrict :
        Set (Fin (SupportRows C).card → F))
  have hrhoS1 : Submodule.map rho S1 ≤ S2 := by
    intro v hv
    rcases Submodule.mem_map.mp hv with ⟨u, hu, rfl⟩
    refine Submodule.span_induction
      (p := fun w _ => rho w ∈ S2) ?_ ?_ ?_ ?_ hu
    · intro x hx
      apply Submodule.subset_span
      change restrict x ∈ C.columns.image restrict
      apply Finset.mem_image.mpr
      refine ⟨x, hx, ?_⟩
      rfl
    · simpa using Submodule.zero_mem S2
    · intro x y _ _ hx hy
      simpa using S2.add_mem hx hy
    · intro c x _ hx
      simpa using S2.smul_mem c hx
  have hextendS2 : Submodule.map extend S2 ≤ S1 := by
    intro v hv
    rcases Submodule.mem_map.mp hv with ⟨u, hu, rfl⟩
    refine Submodule.span_induction
      (p := fun w _ => extend w ∈ S1) ?_ ?_ ?_ ?_ hu
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      have heq : extend (restrict x) = x := by
        funext p
        by_cases hp : p ∈ SupportRows C
        · simp [extend, restrict, hp]
        · simp [extend, hp, hzero_off_support x hx p hp]
      rw [heq]
      exact Submodule.subset_span hx
    · simpa using Submodule.zero_mem S1
    · intro x y _ _ hx hy
      simpa using S1.add_mem hx hy
    · intro c x _ hx
      simpa using S1.smul_mem c hx
  have hextend_rho_on_S1 (x : Fin C.rowCount → F) (hx : x ∈ S1) :
      extend (rho x) = x := by
    refine Submodule.span_induction
      (p := fun w _ => extend (rho w) = w) ?_ ?_ ?_ ?_ hx
    · intro y hy
      funext p
      by_cases hp : p ∈ SupportRows C
      · simp [extend, rho, restrict, hp]
      · simp [extend, hp, hzero_off_support y hy p hp]
    · simp
    · intro x y _ _ hx hy
      simpa using congrArg₂ (· + ·) hx hy
    · intro c x _ hx
      simpa using congrArg (c • ·) hx
  have hrho_extend (y : Fin (SupportRows C).card → F) :
      rho (extend y) = y := by
    funext j
    simp [rho, extend, restrict]
  let rhoRes : S1 →ₗ[F] S2 :=
    { toFun := fun x =>
        ⟨rho x, hrhoS1 (Submodule.mem_map.mpr
          ⟨x, Submodule.coe_mem x, rfl⟩)⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        simp
      map_smul' := by
        intro c x
        apply Subtype.ext
        simp }
  let extendRes : S2 →ₗ[F] S1 :=
    { toFun := fun x =>
        ⟨extend x, hextendS2 (Submodule.mem_map.mpr
          ⟨x, Submodule.coe_mem x, rfl⟩)⟩
      map_add' := by
        intro x y
        apply Subtype.ext
        simp
      map_smul' := by
        intro c x
        apply Subtype.ext
        simp }
  let spanEquiv : S1 ≃ₗ[F] S2 :=
    { rhoRes with
      invFun := extendRes
      left_inv := by
        intro x
        apply Subtype.ext
        exact hextend_rho_on_S1 x x.property
      right_inv := by
        intro y
        apply Subtype.ext
        exact hrho_extend y }
  have hrank :
      LinearRank C = LinearRank (SupportRestriction C) := by
    unfold LinearRank
    rw [hrestriction_columns]
    simpa [S1, S2] using LinearEquiv.finrank_eq spanEquiv
  have hfullspan :=
    FullProfileSpan L (SupportRows C).card k htotal hfit hregime
  have hshifted :
      IsShiftedProfile L k →
        LinearRank C = (SupportRows C).card - 1 := by
    intro hshift
    calc
      LinearRank C = LinearRank (SupportRestriction C) := hrank
      _ = LinearRank
          (FullProfileFamily L (SupportRows C).card k) := by
        unfold LinearRank
        rw [hrestriction_columns, himage_full]
        rfl
      _ = (SupportRows C).card - 1 := (hfullspan.2.1 hshift).2
  have hnotshifted :
      ¬ IsShiftedProfile L k →
        LinearRank C = (SupportRows C).card := by
    intro hnotshift
    calc
      LinearRank C = LinearRank (SupportRestriction C) := hrank
      _ = LinearRank
          (FullProfileFamily L (SupportRows C).card k) := by
        unfold LinearRank
        rw [hrestriction_columns, himage_full]
        rfl
      _ = (SupportRows C).card := (hfullspan.2.2 hnotshift).2
  exact ⟨hsaturated, hrank, hshifted, hnotshifted⟩
