import Tablet.AttainableCardinalities
import Tablet.CoordinateRestriction
import Tablet.ExactProfileCount
import Tablet.ExactProfileUnique
import Tablet.IsProfileUnion
import Tablet.LengthMonotonicity
import Tablet.ProfileBoxSum
import Tablet.ProfileExtremal
import Tablet.ProfileProjection
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Order.UpperLower.Basic

-- [TABLET NODE: ExactProfileCardinalityLe]
theorem ExactProfileCardinalityLe
    {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (r : Nat) (k : Fin s → Nat)
    (C : VectorFamily F)
    (hrank : LinearRank C ≤ r)
    (hprofile : ∀ x ∈ C.columns, IsProfile L k x) :
    C.columns.card ≤ ProfileExtremal L r {h | h = k} := by
-- BODY
  classical
  let profileSet : Set (Fin s → Nat) :=
    (Finset.Iic k : Finset (Fin s → Nat))
  let attainable :=
    AttainableCardinalities (LinearRank (F := F))
      (fun _ x => IsProfileUnion L {h | h = k} x) r
  let bound := ProfileBoxSum L r k
  have current_mem : C.columns.card ∈ attainable := by
    refine ⟨C, hrank, ?_, rfl⟩
    intro x hx
    exact ⟨k, rfl, hprofile x hx⟩
  have profile_finite (n : Nat) (h : Fin s → Nat) :
      {x : Fin n → F | IsProfile L h x}.Finite := by
    apply (Set.Finite.pi' fun _ => (Finset.finite_toSet
      (insert 0 (Finset.univ.biUnion fun i => L.labels i)))).subset
    intro x hx j
    rcases hx.2 j with hx_zero | ⟨i, hi⟩
    · simp [hx_zero]
    · simp
      exact Or.inr ⟨i, hi⟩
  have profile_union_finite (n : Nat) :
      {x : Fin n → F | IsProfileUnion L profileSet x}.Finite := by
    apply (Set.Finite.pi' fun _ => (Finset.finite_toSet
      (insert 0 (Finset.univ.biUnion fun i => L.labels i)))).subset
    intro x hx j
    rcases hx with ⟨h, _, hhx⟩
    rcases hhx.2 j with hx_zero | ⟨i, hi⟩
    · simp [hx_zero]
    · simp
      exact Or.inr ⟨i, hi⟩
  have count_profile_box :
      Set.ncard {x : Fin r → F | IsProfileUnion L profileSet x} =
        bound := by
    have h_union :
        {x : Fin r → F | IsProfileUnion L profileSet x} =
          ⋃ h : {h // h ∈ Finset.Iic k},
            {x : Fin r → F | IsProfile L h.1 x} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨h, hh, hhx⟩
        refine ⟨⟨h, ?_⟩, hhx⟩
        change h ∈ Finset.Iic k
        change h ∈ profileSet at hh
        exact hh
      · rintro ⟨h, hhx⟩
        refine ⟨h.1, ?_, hhx⟩
        change h.1 ∈ profileSet
        change h.1 ∈ Finset.Iic k
        exact h.2
    have h_disjoint :
        Pairwise fun h j : {h // h ∈ Finset.Iic k} =>
          Disjoint
            {x : Fin r → F | IsProfile L h.1 x}
            {x : Fin r → F | IsProfile L j.1 x} := by
      intro h j hhj
      rw [Set.disjoint_left]
      intro x hhx hjx
      simp only [Set.mem_setOf_eq] at hhx hjx
      apply hhj
      apply Subtype.ext
      exact ExactProfileUnique L hhx hjx
    rw [h_union]
    have hcard :
        Set.ncard
            (⋃ h : {h // h ∈ Finset.Iic k},
              {x : Fin r → F | IsProfile L h.1 x}) =
          ∑ᶠ h : {h // h ∈ Finset.Iic k},
            Set.ncard {x : Fin r → F | IsProfile L h.1 x} :=
      Set.ncard_iUnion_of_finite
        (fun h => profile_finite r h.1) h_disjoint
    rw [hcard]
    simp_rw [ExactProfileCount]
    rw [finsum_eq_sum_of_fintype]
    calc
      ∑ h : {h // h ∈ Finset.Iic k},
          ProfileMultinomial r h.1 * LabelProduct L h.1 =
          ∑ h ∈ Finset.Iic k,
            ProfileMultinomial r h * LabelProduct L h := by
        symm
        exact Finset.sum_subtype (Finset.Iic k) (fun _ => Iff.rfl)
          (fun h => ProfileMultinomial r h * LabelProduct L h)
      _ = bound := by
        rfl
  have length_mono {a b : Nat} (hab : a ≤ b) :
      Set.ncard {x : Fin a → F | IsProfileUnion L profileSet x} ≤
        Set.ncard {x : Fin b → F | IsProfileUnion L profileSet x} := by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih =>
        exact ih.trans
          ((LengthMonotonicity L profileSet b (ZMod 2) 0).1)
  have upper : ∀ m ∈ attainable, m ≤ bound := by
    intro m hm
    rcases hm with ⟨D, hDrank, hDprofile, hDcard⟩
    obtain ⟨f, hf, hspan⟩ := CoordinateRestriction D
    let project : (Fin D.rowCount → F) → (Fin (LinearRank D) → F) :=
      fun x i => x (f i)
    have hproject_inj :
        Set.InjOn project (D.columns : Set (Fin D.rowCount → F)) := by
      intro x hx y hy hxy
      have hxspan :
          x ∈ Submodule.span F (D.columns : Set (Fin D.rowCount → F)) :=
        Submodule.subset_span hx
      have hyspan :
          y ∈ Submodule.span F (D.columns : Set (Fin D.rowCount → F)) :=
        Submodule.subset_span hy
      have hsub :
          (⟨x, hxspan⟩ :
              Submodule.span F (D.columns : Set (Fin D.rowCount → F))) =
            ⟨y, hyspan⟩ := by
        apply hspan
        exact hxy
      exact congrArg Subtype.val hsub
    have hproject_subset :
        project '' (D.columns : Set (Fin D.rowCount → F)) ⊆
          {x : Fin (LinearRank D) → F |
            IsProfileUnion L profileSet x} := by
      rintro _ ⟨x, hx, rfl⟩
      rcases hDprofile x hx with ⟨h, hh, hhx⟩
      change h = k at hh
      subst h
      obtain ⟨h', hh'k, hh'x⟩ := ProfileProjection L f hf x k hhx
      exact ⟨h', by simpa [profileSet] using hh'k, hh'x⟩
    calc
      m = D.columns.card := hDcard.symm
      _ = (D.columns : Set (Fin D.rowCount → F)).ncard := by simp
      _ = (project '' (D.columns : Set (Fin D.rowCount → F))).ncard :=
        hproject_inj.ncard_image.symm
      _ ≤ Set.ncard
          {x : Fin (LinearRank D) → F |
            IsProfileUnion L profileSet x} :=
        Set.ncard_le_ncard hproject_subset
          (profile_union_finite (LinearRank D))
      _ ≤ Set.ncard
          {x : Fin r → F | IsProfileUnion L profileSet x} :=
        length_mono hDrank
      _ = bound := count_profile_box
  have attainable_bdd : BddAbove attainable :=
    ⟨bound, upper⟩
  unfold ProfileExtremal
  exact le_csSup attainable_bdd current_mem
