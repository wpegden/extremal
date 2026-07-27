import Tablet.LabelProduct
import Tablet.NonzeroLabelFamily
import Tablet.ProfileMultinomial

-- [TABLET NODE: NonzeroLabelSpecializationIdentities]
theorem NonzeroLabelSpecializationIdentities
    (F : Type) [Field F] [Fintype F] (n k : Nat) :
    ((NonzeroLabelFamily F).labels 0).card =
        Fintype.card F - 1 ∧
      ProfileMultinomial n (fun _ : Fin 1 => k) = n.choose k ∧
      LabelProduct (NonzeroLabelFamily F) (fun _ => k) =
        (Fintype.card F - 1) ^ k := by
-- BODY
  have hcard : ((NonzeroLabelFamily F).labels 0).card = Fintype.card F - 1 := by
    simp [NonzeroLabelFamily]
  have hprofile : ProfileMultinomial n (fun _ : Fin 1 => k) = n.choose k := by
    unfold ProfileMultinomial
    by_cases hkn : k ≤ n
    · simp [hkn, Fin.sum_univ_one]
      have h_univ : (Finset.univ : Finset (Option (Fin 1))) = {some 0, none} := by
        decide
      rw [h_univ]
      have h_ne : (some 0 : Option (Fin 1)) ≠ none := Option.some_ne_none 0
      rw [Nat.binomial_eq_choose h_ne]
      simp
      rw [Nat.add_sub_cancel' hkn]
    · have hlt : n < k := by omega
      simp [hkn, Fin.sum_univ_one, hlt, Nat.choose_eq_zero_of_lt hlt]
  have hlabel : LabelProduct (NonzeroLabelFamily F) (fun _ => k) = (Fintype.card F - 1) ^ k := by
    unfold LabelProduct
    simp [hcard, Fin.prod_univ_one]
  exact And.intro hcard (And.intro hprofile hlabel)