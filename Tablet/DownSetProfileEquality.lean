import Tablet.CoordinateRestriction
import Tablet.ExactProfileCount
import Tablet.ExactProfileUnique
import Tablet.IsProfile
import Tablet.IsProfileUnion
import Tablet.LabelFamily
import Tablet.LengthMonotonicity
import Tablet.LinearRank
import Tablet.ProfileCountSum
import Tablet.ProfileExtremal
import Tablet.ProfileProjection
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Order.UpperLower.Basic

-- [TABLET NODE: DownSetProfileEquality]
theorem DownSetProfileEquality {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (r : Nat) (S : Set (Fin s → Nat))
    (hS : IsLowerSet S) :
    ProfileExtremal L r S = ProfileCountSum L r S := by
-- BODY
  classical
  let bound := ProfileCountSum L r S
  have profile_sum_le {n : Nat} {k : Fin s → Nat} {x : Fin n → F}
      (hx : IsProfile L k x) :
      ∑ i, k i ≤ n := by
    let A : Fin s → Finset (Fin n) :=
      fun i => Finset.univ.filter fun j => x j ∈ L.labels i
    have hpairwise :
        ((Finset.univ : Finset (Fin s)) :
          Set (Fin s)).PairwiseDisjoint A := by
      intro i _ j _ hij
      change Disjoint (A i) (A j)
      rw [Finset.disjoint_left]
      intro a hai haj
      exact Finset.disjoint_left.mp
        (L.pairwise_disjoint hij)
        (Finset.mem_filter.mp hai).2
        (Finset.mem_filter.mp haj).2
    calc
      ∑ i, k i = ∑ i, (A i).card := by
        apply Finset.sum_congr rfl
        intro i _
        exact (hx.1 i).symm
      _ = (Finset.univ.biUnion A).card := by
        rw [Finset.card_biUnion hpairwise]
      _ ≤ Finset.univ.card :=
        Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  have profile_mem_truncated {n : Nat} {k : Fin s → Nat}
      {x : Fin n → F} (hx : IsProfile L k x) :
      k ∈ TruncatedProfiles s n := by
    have hsum := profile_sum_le hx
    unfold TruncatedProfiles
    rw [Finset.mem_filter]
    refine ⟨?_, hsum⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have hki : k i ≤ ∑ j, k j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have profile_finite (n : Nat) (k : Fin s → Nat) :
      {x : Fin n → F | IsProfile L k x}.Finite := by
    apply (Set.Finite.pi' fun _ => (Finset.finite_toSet
      (insert 0 (Finset.univ.biUnion fun i => L.labels i)))).subset
    intro x hx j
    rcases hx.2 j with hx_zero | ⟨i, hi⟩
    · simp [hx_zero]
    · simp
      exact Or.inr ⟨i, hi⟩
  have profile_union_finite (n : Nat) :
      {x : Fin n → F | IsProfileUnion L S x}.Finite := by
    apply (Set.Finite.pi' fun _ => (Finset.finite_toSet
      (insert 0 (Finset.univ.biUnion fun i => L.labels i)))).subset
    intro x hx j
    rcases hx with ⟨k, _, hkx⟩
    rcases hkx.2 j with hx_zero | ⟨i, hi⟩
    · simp [hx_zero]
    · simp
      exact Or.inr ⟨i, hi⟩
  have count_profiles (n : Nat) :
      Set.ncard {x : Fin n → F | IsProfileUnion L S x} =
        ∑ k ∈ TruncatedProfiles s n,
          if k ∈ S then
            ProfileMultinomial n k * LabelProduct L k
          else 0 := by
    let A := (TruncatedProfiles s n).filter fun k => k ∈ S
    have h_union :
        {x : Fin n → F | IsProfileUnion L S x} =
          ⋃ k : {k // k ∈ A},
            {x : Fin n → F | IsProfile L k.1 x} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨k, hkS, hkx⟩
        have hkA : k ∈ A := by
          simp only [A, Finset.mem_filter]
          exact ⟨profile_mem_truncated hkx, hkS⟩
        exact ⟨⟨k, hkA⟩, hkx⟩
      · rintro ⟨k, hkx⟩
        refine ⟨k.1, ?_, hkx⟩
        exact (Finset.mem_filter.mp k.2).2
    have h_disjoint :
        Pairwise fun k h : {k // k ∈ A} =>
          Disjoint
            {x : Fin n → F | IsProfile L k.1 x}
            {x : Fin n → F | IsProfile L h.1 x} := by
      intro k h hkh
      rw [Set.disjoint_left]
      intro x hkx hhx
      simp only [Set.mem_setOf_eq] at hkx hhx
      apply hkh
      apply Subtype.ext
      exact ExactProfileUnique L hkx hhx
    rw [h_union]
    have hcard :
        Set.ncard
            (⋃ k : {k // k ∈ A},
              {x : Fin n → F | IsProfile L k.1 x}) =
          ∑ᶠ k : {k // k ∈ A},
            Set.ncard {x : Fin n → F | IsProfile L k.1 x} :=
      Set.ncard_iUnion_of_finite
        (fun (k : {k // k ∈ A}) => profile_finite n k.1)
        h_disjoint
    rw [hcard]
    simp_rw [ExactProfileCount]
    rw [finsum_eq_sum_of_fintype]
    calc
      ∑ k : {k // k ∈ A},
          ProfileMultinomial n k.1 * LabelProduct L k.1 =
          ∑ k ∈ A,
            ProfileMultinomial n k * LabelProduct L k := by
        symm
        exact Finset.sum_subtype A (fun _ => Iff.rfl)
          (fun k => ProfileMultinomial n k * LabelProduct L k)
      _ = ∑ k ∈ TruncatedProfiles s n,
          if k ∈ S then
            ProfileMultinomial n k * LabelProduct L k
          else 0 := by
        simp [A, Finset.sum_filter]
  have length_mono {a b : Nat} (hab : a ≤ b) :
      Set.ncard {x : Fin a → F | IsProfileUnion L S x} ≤
        Set.ncard {x : Fin b → F | IsProfileUnion L S x} := by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih =>
        exact ih.trans
          ((LengthMonotonicity L S b (ZMod 2) 0).1)
  have upper :
      ∀ m ∈ AttainableCardinalities (LinearRank (F := F))
        (fun _ x => IsProfileUnion L S x) r,
        m ≤ bound := by
    intro m hm
    rcases hm with ⟨C, hCrank, hCprofile, hCcard⟩
    obtain ⟨f, hf, hspan⟩ := CoordinateRestriction C
    let project : (Fin C.rowCount → F) → (Fin (LinearRank C) → F) :=
      fun x i => x (f i)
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
          (⟨x, hxspan⟩ :
              Submodule.span F (C.columns : Set (Fin C.rowCount → F))) =
            ⟨y, hyspan⟩ := by
        apply hspan
        exact hxy
      exact congrArg Subtype.val hsub
    have hproject_subset :
        project '' (C.columns : Set (Fin C.rowCount → F)) ⊆
          {x : Fin (LinearRank C) → F | IsProfileUnion L S x} := by
      rintro _ ⟨x, hx, rfl⟩
      rcases hCprofile x hx with ⟨k, hkS, hkx⟩
      obtain ⟨k', hk'k, hk'x⟩ := ProfileProjection L f hf x k hkx
      exact ⟨k', hS hk'k hkS, hk'x⟩
    calc
      m = C.columns.card := hCcard.symm
      _ = (C.columns : Set (Fin C.rowCount → F)).ncard := by simp
      _ = (project '' (C.columns : Set (Fin C.rowCount → F))).ncard :=
        hproject_inj.ncard_image.symm
      _ ≤ Set.ncard
          {x : Fin (LinearRank C) → F | IsProfileUnion L S x} :=
        Set.ncard_le_ncard hproject_subset
          (profile_union_finite (LinearRank C))
      _ ≤ Set.ncard {x : Fin r → F | IsProfileUnion L S x} :=
        length_mono hCrank
      _ = bound := by
        simpa [bound, ProfileCountSum] using count_profiles r
  have attained :
      bound ∈ AttainableCardinalities (LinearRank (F := F))
        (fun _ x => IsProfileUnion L S x) r := by
    let V : Set (Fin r → F) :=
      {x : Fin r → F | IsProfileUnion L S x}
    have hVfinite : V.Finite := profile_union_finite r
    let C : VectorFamily F :=
      { rowCount := r
        columns := hVfinite.toFinset }
    refine ⟨C, ?_, ?_, ?_⟩
    · change Module.finrank F
          (Submodule.span F
            (C.columns : Set (Fin C.rowCount → F))) ≤ r
      calc
        Module.finrank F
            (Submodule.span F
              (C.columns : Set (Fin C.rowCount → F))) ≤
            Module.finrank F (Fin r → F) :=
          Submodule.finrank_le _
        _ = r := Module.finrank_fin_fun F
    · intro x hx
      exact (hVfinite.mem_toFinset.mp (by simpa [C] using hx))
    · change
        hVfinite.toFinset.card = bound
      rw [← Set.ncard_eq_toFinset_card V hVfinite]
      simpa [bound, ProfileCountSum] using count_profiles r
  unfold ProfileExtremal
  apply le_antisymm
  · apply upper
    exact Nat.sSup_mem ⟨bound, attained⟩ ⟨bound, upper⟩
  · exact le_csSup ⟨bound, upper⟩ attained
