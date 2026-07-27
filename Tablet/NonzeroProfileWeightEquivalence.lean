import Tablet.IsProfile
import Tablet.NonzeroLabelFamily
import Mathlib.Data.Set.Card

-- [TABLET NODE: NonzeroProfileWeightEquivalence]
theorem NonzeroProfileWeightEquivalence
    {F : Type} [Field F] [Fintype F] {n k : Nat}
    (x : Fin n → F) :
    IsProfile (NonzeroLabelFamily F) (fun _ => k) x ↔
      (Function.support x).ncard = k := by
-- BODY
  classical
  rw [Set.ncard_eq_toFinset_card]
  simp only [IsProfile, NonzeroLabelFamily, Function.support]
  constructor
  · rintro ⟨hcount, -⟩
    simpa using hcount 0
  · intro hcount
    constructor
    · intro i
      simpa using hcount
    · intro j
      by_cases hzero : x j = 0
      · exact Or.inl hzero
      · exact Or.inr ⟨0, by simp [hzero]⟩
