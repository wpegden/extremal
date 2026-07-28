import Tablet.Preamble

-- [TABLET NODE: UnimodalAlternatingSumBound]
theorem UnimodalAlternatingSumBound
    (a : Nat → Nat) (k t : Nat) (ht : t ≤ k)
    (hleft : ∀ s, s < t → a s ≤ a (s + 1))
    (hright : ∀ s, t ≤ s → s < k → a (s + 1) ≤ a s) :
    Int.natAbs
        (∑ s ∈ Finset.range (k + 1), (-1 : Int) ^ s * (a s : Int)) ≤
      a t := by
-- BODY
  let f : Nat → Int := fun s => (-1 : Int) ^ s * (a s : Int)
  let L : Nat → Int :=
    fun m => (-1 : Int) ^ m * ∑ s ∈ Finset.range (m + 1), f s
  let R : Nat → Int :=
    fun s => (-1 : Int) ^ s * ∑ j ∈ Finset.Ico s (k + 1), f j
  have hsign_mul (m : Nat) :
      (-1 : Int) ^ m * (-1 : Int) ^ m = 1 := by
    rw [← pow_add]
    exact (show Even (m + m) by exact ⟨m, by omega⟩).neg_one_pow
  have hLsucc (m : Nat) : L (m + 1) = (a (m + 1) : Int) - L m := by
    have hs : (-1 : Int) ^ (m + 1) = -((-1 : Int) ^ m) := by
      rw [pow_succ]
      ring
    simp only [L, Finset.sum_range_succ, f]
    rw [hs]
    nlinarith [hsign_mul m]
  have hRstep (s : Nat) (hsk : s < k) :
      R s = (a s : Int) - R (s + 1) := by
    dsimp only [R]
    rw [show (∑ j ∈ Finset.Ico s (k + 1), f j) =
        f s + ∑ j ∈ Finset.Ico (s + 1) (k + 1), f j by
      exact Finset.sum_eq_sum_Ico_succ_bot (by omega) f]
    have hs : (-1 : Int) ^ (s + 1) = -((-1 : Int) ^ s) := by
      rw [pow_succ]
      ring
    simp only [f]
    rw [hs]
    nlinarith [hsign_mul s]
  have hprefix : ∀ m, m ≤ t → 0 ≤ L m ∧ L m ≤ (a m : Int) := by
    intro m hmt
    induction m with
    | zero =>
        simp [L, f]
    | succ m ih =>
        have ih' := ih (by omega)
        have hmono : (a m : Int) ≤ (a (m + 1) : Int) := by
          exact_mod_cast hleft m (by omega)
        rw [hLsucc]
        omega
  have htail : ∀ s, t ≤ s → s ≤ k →
      0 ≤ R s ∧ R s ≤ (a s : Int) := by
    intro s hts hsk
    refine Nat.decreasingInduction' (m := s) (n := k)
      (P := fun j => t ≤ j → 0 ≤ R j ∧ R j ≤ (a j : Int)) ?_ hsk ?_ hts
    · intro j hjk _ ih htj
      have ih' := ih (by omega)
      have hmono : (a (j + 1) : Int) ≤ (a j : Int) := by
        exact_mod_cast hright j htj hjk
      rw [hRstep j hjk]
      omega
    · intro _
      have hRk : R k = (a k : Int) := by
        simp only [R, f]
        rw [show Finset.Ico k (k + 1) = {k} by
          ext j
          simp]
        simp only [Finset.sum_singleton]
        nlinarith [hsign_mul k]
      rw [hRk]
      omega
  have hsplit (htk : t < k) :
      (-1 : Int) ^ t * ∑ s ∈ Finset.range (k + 1), f s =
        L t - R (t + 1) := by
    rw [← Finset.sum_range_add_sum_Ico f (by omega : t + 1 ≤ k + 1)]
    simp only [L, R, pow_succ]
    ring
  have hnorm :
      -(a t : Int) ≤
          (-1 : Int) ^ t * ∑ s ∈ Finset.range (k + 1), f s ∧
        (-1 : Int) ^ t * ∑ s ∈ Finset.range (k + 1), f s ≤
          (a t : Int) := by
    by_cases htk : t = k
    · subst k
      have hp := hprefix t le_rfl
      simpa only [L] using And.intro (by omega : -(a t : Int) ≤ L t) hp.2
    · have hlt : t < k := by omega
      have hp := hprefix t le_rfl
      have hr := htail (t + 1) (by omega) (by omega)
      have hmono : (a (t + 1) : Int) ≤ (a t : Int) := by
        exact_mod_cast hright t le_rfl hlt
      rw [hsplit hlt]
      omega
  have habsnorm :
      Int.natAbs
          ((-1 : Int) ^ t * ∑ s ∈ Finset.range (k + 1), f s) ≤
        a t := by
    apply Int.ofNat_le.mp
    rw [Int.natCast_natAbs]
    exact abs_le.mpr hnorm
  simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg,
    Int.natAbs_one, one_pow, one_mul, f] using habsnorm
