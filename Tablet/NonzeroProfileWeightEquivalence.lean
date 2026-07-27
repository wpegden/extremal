import Tablet.IsProfile
import Tablet.NonzeroLabelFamily
import Tablet.Weight

-- [TABLET NODE: NonzeroProfileWeightEquivalence]
theorem NonzeroProfileWeightEquivalence
    {F : Type} [Field F] [Fintype F] {n k : Nat}
    (x : Fin n → F) :
    IsProfile (NonzeroLabelFamily F) (fun _ => k) x ↔
      Weight x = k := by
-- BODY
  classical
  simp only [IsProfile, NonzeroLabelFamily, Weight]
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
