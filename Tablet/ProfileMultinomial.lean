import Tablet.Preamble
import Mathlib.Data.Nat.Choose.Multinomial

-- [TABLET NODE: ProfileMultinomial]
def ProfileMultinomial {s : Nat} (n : Nat) (k : Fin s → Nat) : Nat :=
-- BODY
  if ∑ i, k i ≤ n then
    Nat.multinomial Finset.univ (fun i : Option (Fin s) =>
      match i with
      | none => n - ∑ j, k j
      | some j => k j)
  else 0
