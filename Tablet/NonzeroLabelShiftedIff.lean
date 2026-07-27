import Tablet.IsShiftedProfile
import Tablet.NonzeroLabelFamily
import Tablet.NonzeroLabelSpecializationIdentities
import Mathlib.Tactic

-- [TABLET NODE: NonzeroLabelShiftedIff]
theorem NonzeroLabelShiftedIff
    (F : Type) [Field F] [Fintype F] (k : Nat) :
    IsShiftedProfile (NonzeroLabelFamily F) (fun _ => k) ↔
      Fintype.card F = 2 ∧ Even k := by
-- BODY
  classical
  have hcard_label : ((NonzeroLabelFamily F).labels 0).card = Fintype.card F - 1 :=
    (NonzeroLabelSpecializationIdentities F 0 k).1
  have hlabels_eq : ((NonzeroLabelFamily F).labels 0) = Finset.univ.erase 0 := rfl
  constructor
  · intro h
    rcases h with ⟨ell, hell_singleton, hell_sum⟩
    have h_singleton : ((NonzeroLabelFamily F).labels 0) = {ell 0} := hell_singleton 0
    have hcard_singleton : ((NonzeroLabelFamily F).labels 0).card = 1 := by
      rw [h_singleton]
      simp
    have hq : Fintype.card F = 2 := by
      rw [hcard_label] at hcard_singleton
      omega
    have h_ell0_ne_zero : ell 0 ≠ 0 := by
      have hmem : ell 0 ∈ ((NonzeroLabelFamily F).labels 0) := by
        rw [h_singleton]
        simp
      rw [hlabels_eq] at hmem
      exact (Finset.mem_erase.mp hmem).1
    have h_ell0_eq_one : ell 0 = 1 := by
      have h1_mem_erase : (1 : F) ∈ Finset.univ.erase (0 : F) := by
        apply Finset.mem_erase.mpr
        exact ⟨by norm_num, Finset.mem_univ _⟩
      have h1_mem_singleton : (1 : F) ∈ ({ell 0} : Finset F) := by
        rw [← h_singleton, hlabels_eq]
        exact h1_mem_erase
      simpa [eq_comm] using h1_mem_singleton
    have hk_zero : (k : F) = 0 := by
      have hsum : ∑ i : Fin 1, (k : F) * ell i = 0 := hell_sum
      simpa [Fin.sum_univ_one, h_ell0_eq_one] using hsum
    have h_even : Even k := by
      haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
      have hchar : CharP F 2 := charP_of_card_eq_prime (R := F) (hR := hq)
      have h := (CharP.cast_eq_zero_iff F 2 k).mp hk_zero
      rcases h with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      calc
        k = 2 * t := ht
        _ = t + t := by ring
    exact And.intro hq h_even
  · intro ⟨hq, heven⟩
    haveI : Fact (Nat.Prime 2) := ⟨by norm_num⟩
    have hchar : CharP F 2 := charP_of_card_eq_prime (R := F) (hR := hq)
    have hk_zero : (k : F) = 0 := by
      apply (CharP.cast_eq_zero_iff F 2 k).mpr
      rcases heven with ⟨t, ht⟩
      refine ⟨t, ?_⟩
      calc
        k = t + t := ht
        _ = 2 * t := by ring
    let ell : Fin 1 → F := fun _ => 1
    have hell_singleton : ∀ i : Fin 1, ((NonzeroLabelFamily F).labels i) = {ell i} := by
      intro i
      have h_univ_eq : (Finset.univ : Finset F) = {0, 1} := by
        apply (Finset.eq_of_subset_of_card_le (by simp) ?_).symm
        simp [hq]
      have h_labels_val : ((NonzeroLabelFamily F).labels i) = ((NonzeroLabelFamily F).labels 0) := by
        unfold NonzeroLabelFamily
        simp
      rw [h_labels_val, hlabels_eq, h_univ_eq]
      simp [ell]
    have hell_sum : ∑ i : Fin 1, (k : F) * ell i = 0 := by
      simp [ell, hk_zero, Fin.sum_univ_one]
    exact ⟨ell, hell_singleton, hell_sum⟩