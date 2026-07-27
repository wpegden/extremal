import Tablet.ActiveLabelFamily
import Tablet.ActiveProfile
import Tablet.IsProfile
import Mathlib.Tactic

-- [TABLET NODE: ActiveProfileExactEquiv]
theorem ActiveProfileExactEquiv {F : Type} [Zero F] {s n : Nat}
    (L : LabelFamily F s) (k : Fin s → Nat) (x : Fin n → F) :
    IsProfile L k x ↔
      IsProfile (ActiveLabelFamily L k) (ActiveProfile k) x := by
-- BODY
  classical
  constructor
  · intro h
    rcases h with ⟨hcnt, hcov⟩
    constructor
    · intro i
      have hlabel : (ActiveLabelFamily L k).labels i = L.labels (ActiveProfileReindex k i).1 := rfl
      have hval : (ActiveProfile k) i = k (ActiveProfileReindex k i).1 := rfl
      rw [hlabel, hval]
      exact hcnt (ActiveProfileReindex k i).1
    · intro j
      rcases hcov j with (hzero | ⟨i', hi'⟩)
      · left; exact hzero
      · right
        have hkpos : 0 < k i' := by
          by_contra! hkzero
          have hcard := hcnt i'
          have hcard_zero : k i' = 0 := by omega
          have hmem_filter : j ∈ Finset.univ.filter (fun j => x j ∈ L.labels i') := by
            apply Finset.mem_filter.mpr
            exact ⟨Finset.mem_univ _, hi'⟩
          have hcard_pos : 0 < ((Finset.univ.filter fun j => x j ∈ L.labels i').card) :=
            Finset.card_pos.mpr ⟨j, hmem_filter⟩
          rw [hcard, hcard_zero] at hcard_pos
          exact lt_irrefl 0 hcard_pos
        let idx : ActiveProfileIndex k := ⟨i', hkpos⟩
        have hsurj := (ActiveProfileReindex k).surjective
        rcases hsurj idx with ⟨i, hi_eq⟩
        use i
        have hmem : x j ∈ (ActiveLabelFamily L k).labels i := by
          simpa [ActiveLabelFamily, hi_eq] using hi'
        exact hmem
  · intro h
    rcases h with ⟨hcnt, hcov⟩
    constructor
    · intro i'
      by_cases hkzero : k i' = 0
      · rw [hkzero]
        apply Finset.card_eq_zero.mpr
        rw [Finset.filter_eq_empty_iff]
        intro j hj_univ
        rcases hcov j with (hzero | ⟨i, hi_mem⟩)
        · have hzero_not_mem := L.zero_not_mem i'
          rw [hzero]
          exact hzero_not_mem
        · -- hi_mem : x j ∈ (ActiveLabelFamily L k).labels i = L.labels ((ActiveProfileReindex k i).1)
          have hmem_active : x j ∈ L.labels (ActiveProfileReindex k i).1 := by
            simpa [ActiveLabelFamily] using hi_mem
          by_cases heq : (ActiveProfileReindex k i).1 = i'
          · -- then k i' = k ((ActiveProfileReindex k i).1) > 0, contradiction
            have hpos : 0 < k (ActiveProfileReindex k i).1 := (ActiveProfileReindex k i).2
            rw [heq] at hpos
            rw [hkzero] at hpos
            exact absurd hpos (lt_irrefl 0)
          · -- distinct, pairwise disjoint
            -- We need to show x j ∉ L.labels i'
            -- But we only know x j ∈ L.labels ((ActiveProfileReindex k i).1)
            -- We can't derive a contradiction from this alone.
            -- The paper proof says: suppose x_j ∈ L_i, then i cannot be inactive.
            -- Here i' is the original index with k i' = 0.
            -- We have x j ∈ L.labels ((ActiveProfileReindex k i).1) for some active index i.
            -- Since (ActiveProfileReindex k i).1 ≠ i', by disjointness the sets are disjoint.
            -- But x j is only in one of them, so no contradiction.
            -- Wait, I need to re-read the paper proof more carefully.
            -- The paper says: "If k_i = 0, no coordinate can have its entry in L_i."
            -- This is because if x_a ∈ L_i, then active coverage says either x_a = 0 (impossible since 0 ∉ L_i) or x_a ∈ L_j^+ = L_{ρ(j)} for some j.
            -- Since ρ(j) is active and i is inactive, they are distinct.
            -- Then the two memberships contradict pairwise disjointness.
            -- So we need to use the coverage condition of the ACTIVE family to derive a contradiction.
            -- We have hcov j which gives x j = 0 or x j ∈ (ActiveLabelFamily L k).labels i for some i.
            -- If x j = 0, then 0 ∈ L.labels i' which contradicts zero_not_mem.
            -- If x j ∈ (ActiveLabelFamily L k).labels i, then as above.
            -- But we need to use hcov j to get a second membership.
            -- Actually, hcov j gives us that x j is in some active label set.
            -- But hi_mem already tells us that. The issue is we need to show x j ∉ L.labels i'.
            -- From hcov j we know x j is in some active label set L_{ρ(i)}.
            -- If ρ(i) = i', then k i' > 0, contradicting hkzero.
            -- If ρ(i) ≠ i', then by disjointness, x j cannot be in both L_{ρ(i)} and L_{i'}.
            -- But we only know x j ∈ L_{ρ(i)}. We don't know x j ∈ L_{i'}.
            -- Hmm, but we're trying to prove x j ∉ L_{i'}.
            -- Actually, we can argue: if x j ∈ L_{i'}, then since ρ(i) ≠ i' and the sets are disjoint,
            -- x j cannot be in L_{ρ(i)}, contradicting hi_mem.
            -- So x j ∉ L_{i'}.
            -- That's the right argument!
            intro hmem_i'
            have hpd := L.pairwise_disjoint heq
            have hmem_inter : x j ∈ (L.labels (ActiveProfileReindex k i).1 ∩ L.labels i') :=
              Finset.mem_inter.mpr ⟨hmem_active, hmem_i'⟩
            have h_empty : L.labels (ActiveProfileReindex k i).1 ∩ L.labels i' = ∅ :=
              Finset.disjoint_iff_inter_eq_empty.mp hpd
            rw [h_empty] at hmem_inter
            simpa using hmem_inter
      · have hkpos : 0 < k i' := Nat.pos_of_ne_zero hkzero
        let idx : ActiveProfileIndex k := ⟨i', hkpos⟩
        have hsurj := (ActiveProfileReindex k).surjective
        rcases hsurj idx with ⟨i, hi_eq⟩
        have hlabel : (ActiveLabelFamily L k).labels i = L.labels i' := by
          dsimp [ActiveLabelFamily]
          have : (ActiveProfileReindex k i).1 = i' := by
            have := congrArg Subtype.val hi_eq
            simpa using this
          rw [this]
        have hval : (ActiveProfile k) i = k i' := by
          dsimp [ActiveProfile]
          have : (ActiveProfileReindex k i).1 = i' := by
            have := congrArg Subtype.val hi_eq
            simpa using this
          rw [this]
        have hcnt_i := hcnt i
        rw [hlabel, hval] at hcnt_i
        exact hcnt_i
    · intro j
      rcases hcov j with (hzero | ⟨i, hi⟩)
      · left; exact hzero
      · right
        use (ActiveProfileReindex k i).1
        simpa [ActiveLabelFamily] using hi