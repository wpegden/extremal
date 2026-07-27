import Tablet.PositiveWeightSpecialization
import Tablet.WeightIdealEquality
import Tablet.WeightExtremal
import Mathlib.Tactic

-- [TABLET NODE: TMainSpecial]
theorem TMainSpecial (q k : Nat) (hq : 1 < q) :
    ∃ R : Nat, 1 ≤ R ∧
      ∀ (F : Type) [Field F] [Fintype F],
        Fintype.card F = q →
        ∀ r : Nat, R ≤ r →
          ((q = 2 ∧ Even k) →
            WeightExtremal F r {i | i = k} =
              (r + 1).choose k) ∧
          ((q ≠ 2 ∨ ¬ Even k) →
            WeightExtremal F r {i | i = k} =
              r.choose k * (q - 1) ^ k) := by
-- BODY
  by_cases hk : k = 0
  · subst k
    refine ⟨1, by omega, ?_⟩
    intro F _ _ hcard r hr
    have hsets : {i : Nat | i = 0} = {i : Nat | i ≤ 0} := by
      ext i
      simp
    have hzero : WeightExtremal F r {i | i = 0} = 1 := by
      rw [hsets]
      simpa using WeightIdealEquality F r 0
    constructor
    · intro hshifted
      rw [hzero]
      simp
    · intro hnonshifted
      rw [hzero]
      simp
  · exact PositiveWeightSpecialization q k hq (Nat.pos_of_ne_zero hk)
