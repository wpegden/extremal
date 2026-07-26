import Tablet.Preamble

-- [TABLET NODE: SparseTorusFunctional]
theorem SparseTorusFunctional
    (F : Type) [Field F] [Fintype F]
    (hcard : 3 ≤ Fintype.card F) {r : Nat} (coefficients : Fin r → F)
    (hnonzero :
      ∀ v : Fin r → F, (∀ i, v i ≠ 0) →
        ∑ i : Fin r, coefficients i * v i ≠ 0) :
    Set.ncard {i | coefficients i ≠ 0} ≤ 1 := by
-- BODY
  sorry
