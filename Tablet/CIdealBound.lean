import Tablet.CoWeightExtremal
import Tablet.CoWeightIdealEquality
import Tablet.DownSetProfileEquality
import Tablet.IsProfileUnion
import Tablet.ProfileBoxSum
import Tablet.ProfileCountSum
import Tablet.ProfileExtremal
import Tablet.ProfileMultinomial
import Tablet.WeightExtremal
import Tablet.WeightIdealEquality

-- [TABLET NODE: CIdealBound]
theorem CIdealBound
    (K : Type) [Field K] [Fintype K]
    {F : Type} [Field F] {s : Nat} (hs : 0 < s)
    (L : LabelFamily F s) (r k : Nat) (profile : Fin s → Nat) :
    CoWeightExtremal K r {i | i = k} ≤
        ∑ i ∈ Finset.range (k + 1),
          r.choose i * (Fintype.card K - 1) ^ (r - i) ∧
      ProfileExtremal L r {k' | k' = profile} ≤
        ProfileBoxSum L r profile ∧
      WeightExtremal K r {i | i = k} ≤
        ∑ i ∈ Finset.range (k + 1),
          r.choose i * (Fintype.card K - 1) ^ i := by
-- BODY
  classical
  let coExact :=
    AttainableCardinalities (LinearRank (F := K))
      (fun _ x => CoWeight x ∈ {i | i = k}) r
  let coIdeal :=
    AttainableCardinalities (LinearRank (F := K))
      (fun _ x => CoWeight x ∈ {i | i ≤ k}) r
  have co_subset : coExact ⊆ coIdeal := by
    intro m hm
    rcases hm with ⟨C, hCrank, hCweight, hCcard⟩
    refine ⟨C, hCrank, ?_, hCcard⟩
    intro x hx
    exact (hCweight x hx).le
  have co_nonempty : coExact.Nonempty := by
    refine ⟨0, ?_⟩
    let C : VectorFamily K :=
      { rowCount := 0
        columns := ∅ }
    refine ⟨C, ?_, ?_, rfl⟩
    · simp [C, LinearRank]
    · simp [C]
  have co_formula_pos :
      0 < ∑ i ∈ Finset.range (k + 1),
        r.choose i * (Fintype.card K - 1) ^ (r - i) := by
    have hq : 0 < Fintype.card K - 1 :=
      Nat.sub_pos_of_lt Fintype.one_lt_card
    have hzero : 0 ∈ Finset.range (k + 1) := by simp
    have hterm :
        0 < r.choose 0 * (Fintype.card K - 1) ^ (r - 0) := by
      simp [hq]
    exact hterm.trans_le
      (Finset.single_le_sum
        (fun i _ => Nat.zero_le
          (r.choose i * (Fintype.card K - 1) ^ (r - i)))
        hzero)
  have co_bdd : BddAbove coIdeal := by
    by_contra h
    have hz : sSup coIdeal = 0 := Nat.sSup_of_not_bddAbove h
    have heq := CoWeightIdealEquality K r k
    change sSup coIdeal =
      ∑ i ∈ Finset.range (k + 1),
        r.choose i * (Fintype.card K - 1) ^ (r - i) at heq
    rw [hz] at heq
    exact (Nat.ne_of_gt co_formula_pos) heq.symm
  have co_bound :
      CoWeightExtremal K r {i | i = k} ≤
        ∑ i ∈ Finset.range (k + 1),
          r.choose i * (Fintype.card K - 1) ^ (r - i) := by
    rw [← CoWeightIdealEquality K r k]
    unfold CoWeightExtremal
    exact csSup_le_csSup co_bdd co_nonempty co_subset

  let profileExact :=
    AttainableCardinalities (LinearRank (F := F))
      (fun _ x => IsProfileUnion L {k' | k' = profile} x) r
  let profileIdeal :=
    AttainableCardinalities (LinearRank (F := F))
      (fun _ x => IsProfileUnion L {k' | k' ≤ profile} x) r
  have profile_subset : profileExact ⊆ profileIdeal := by
    intro m hm
    rcases hm with ⟨C, hCrank, hCprofile, hCcard⟩
    refine ⟨C, hCrank, ?_, hCcard⟩
    intro x hx
    rcases hCprofile x hx with ⟨sprofile, hsprofile, hxprofile⟩
    exact ⟨sprofile, hsprofile.le, hxprofile⟩
  have profile_nonempty : profileExact.Nonempty := by
    refine ⟨0, ?_⟩
    let C : VectorFamily F :=
      { rowCount := 0
        columns := ∅ }
    refine ⟨C, ?_, ?_, rfl⟩
    · simp [C, LinearRank]
    · simp [C]
  have profile_lower : IsLowerSet {k' : Fin s → Nat | k' ≤ profile} := by
    intro a b hab hb
    exact hab.trans hb
  have profile_count_eq :
      ProfileCountSum L r {k' | k' ≤ profile} =
        ProfileBoxSum L r profile := by
    let A :=
      (TruncatedProfiles s r).filter fun k' => k' ≤ profile
    have hA_subset : A ⊆ Finset.Iic profile := by
      intro k' hk'
      simpa [A] using (Finset.mem_filter.mp hk').2
    have htruncated_of_sum_le (k' : Fin s → Nat)
        (hk'sum : ∑ i, k' i ≤ r) :
        k' ∈ TruncatedProfiles s r := by
      rw [TruncatedProfiles, Finset.mem_filter]
      refine ⟨?_, hk'sum⟩
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range, Nat.lt_succ_iff]
      exact
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)).trans hk'sum
    calc
      ProfileCountSum L r {k' | k' ≤ profile} =
          ∑ k' ∈ A,
            ProfileMultinomial r k' * LabelProduct L k' := by
        simp [ProfileCountSum, A, Finset.sum_filter]
        rfl
      _ = ∑ k' ∈ Finset.Iic profile,
            ProfileMultinomial r k' * LabelProduct L k' := by
        apply Finset.sum_subset hA_subset
        intro k' hk'Iic hk'notA
        have hk'nottruncated : k' ∉ TruncatedProfiles s r := by
          intro hk'truncated
          exact hk'notA (Finset.mem_filter.mpr
            ⟨hk'truncated, by simpa using hk'Iic⟩)
        have hk'sum : ¬∑ i, k' i ≤ r := by
          intro hk'sum
          exact hk'nottruncated (htruncated_of_sum_le k' hk'sum)
        simp [ProfileMultinomial, hk'sum]
      _ = ProfileBoxSum L r profile := by
        rfl
  have profile_formula_pos : 0 < ProfileBoxSum L r profile := by
    have hzero :
        (fun _ : Fin s => 0) ∈ Finset.Iic profile := by
      rw [Finset.mem_Iic]
      intro i
      exact Nat.zero_le _
    have hterm :
        0 < ProfileMultinomial r (fun _ : Fin s => 0) *
          LabelProduct L (fun _ : Fin s => 0) := by
      simpa [ProfileMultinomial, LabelProduct] using
        (Nat.multinomial_pos
          (Finset.univ : Finset (Option (Fin s)))
          (fun i =>
            match i with
            | none => r
            | some _ => 0))
    exact hterm.trans_le
      (Finset.single_le_sum
        (fun k' _ => Nat.zero_le
          (ProfileMultinomial r k' * LabelProduct L k'))
        hzero)
  have profile_bdd : BddAbove profileIdeal := by
    by_contra h
    have hz : sSup profileIdeal = 0 := Nat.sSup_of_not_bddAbove h
    have heq :=
      DownSetProfileEquality L r {k' : Fin s → Nat | k' ≤ profile}
        profile_lower
    change sSup profileIdeal =
      ProfileCountSum L r {k' | k' ≤ profile} at heq
    rw [hz, profile_count_eq] at heq
    exact (Nat.ne_of_gt profile_formula_pos) heq.symm
  have profile_bound :
      ProfileExtremal L r {k' | k' = profile} ≤
        ProfileBoxSum L r profile := by
    rw [← profile_count_eq,
      ← DownSetProfileEquality L r {k' : Fin s → Nat | k' ≤ profile}
        profile_lower]
    unfold ProfileExtremal
    exact csSup_le_csSup profile_bdd profile_nonempty profile_subset

  let weightExact :=
    AttainableCardinalities (LinearRank (F := K))
      (fun _ x => (Function.support x).ncard ∈ {i | i = k}) r
  let weightIdeal :=
    AttainableCardinalities (LinearRank (F := K))
      (fun _ x => (Function.support x).ncard ∈ {i | i ≤ k}) r
  have weight_subset : weightExact ⊆ weightIdeal := by
    intro m hm
    rcases hm with ⟨C, hCrank, hCweight, hCcard⟩
    refine ⟨C, hCrank, ?_, hCcard⟩
    intro x hx
    exact (hCweight x hx).le
  have weight_nonempty : weightExact.Nonempty := by
    refine ⟨0, ?_⟩
    let C : VectorFamily K :=
      { rowCount := 0
        columns := ∅ }
    refine ⟨C, ?_, ?_, rfl⟩
    · simp [C, LinearRank]
    · simp [C]
  have weight_formula_pos :
      0 < ∑ i ∈ Finset.range (k + 1),
        r.choose i * (Fintype.card K - 1) ^ i := by
    have hzero : 0 ∈ Finset.range (k + 1) := by simp
    have hterm :
        0 < r.choose 0 * (Fintype.card K - 1) ^ 0 := by
      simp
    exact hterm.trans_le
      (Finset.single_le_sum
        (fun i _ => Nat.zero_le
          (r.choose i * (Fintype.card K - 1) ^ i))
        hzero)
  have weight_bdd : BddAbove weightIdeal := by
    by_contra h
    have hz : sSup weightIdeal = 0 := Nat.sSup_of_not_bddAbove h
    have heq := WeightIdealEquality K r k
    change sSup weightIdeal =
      ∑ i ∈ Finset.range (k + 1),
        r.choose i * (Fintype.card K - 1) ^ i at heq
    rw [hz] at heq
    exact (Nat.ne_of_gt weight_formula_pos) heq.symm
  have weight_bound :
      WeightExtremal K r {i | i = k} ≤
        ∑ i ∈ Finset.range (k + 1),
          r.choose i * (Fintype.card K - 1) ^ i := by
    rw [← WeightIdealEquality K r k]
    unfold WeightExtremal
    exact csSup_le_csSup weight_bdd weight_nonempty weight_subset
  exact ⟨co_bound, profile_bound, weight_bound⟩
