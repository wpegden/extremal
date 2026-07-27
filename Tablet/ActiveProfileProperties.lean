import Tablet.ActiveLabelCard
import Tablet.ActiveProfile
import Mathlib.Tactic

-- [TABLET NODE: ActiveProfileProperties]
theorem ActiveProfileProperties {s : Nat} (k labelCard : Fin s → Nat)
    (htotal : 0 < ∑ i, k i) (hlabelCard : ∀ i, 0 < labelCard i) :
    0 < Fintype.card (ActiveProfileIndex k) ∧
      (∀ j, 0 < ActiveProfile k j) ∧
      (∀ j, 0 < ActiveLabelCard labelCard k j) ∧
      (s = 1 →
        (∀ i, 0 < k i) ∧
          Fintype.card (ActiveProfileIndex k) = 1) ∧
      ((∀ i, labelCard i = 1) →
        ∀ j, ActiveLabelCard labelCard k j = 1) := by
-- BODY
  have h_nonempty_index : Nonempty (ActiveProfileIndex k) := by
    have h_exists_pos : ∃ i : Fin s, 0 < k i := by
      by_contra h
      have h_all_zero : ∀ i : Fin s, k i = 0 := by
        intro i
        have hi_not_pos : ¬ 0 < k i := by
          intro hpos
          apply h
          exact ⟨i, hpos⟩
        exact Nat.eq_zero_of_not_pos hi_not_pos
      have h_sum_zero : ∑ i : Fin s, k i = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        exact h_all_zero i
      rw [h_sum_zero] at htotal
      exact lt_irrefl 0 htotal
    rcases h_exists_pos with ⟨i, hi⟩
    exact ⟨⟨i, hi⟩⟩
  have h_card_pos : 0 < Fintype.card (ActiveProfileIndex k) := by
    have : Nonempty (ActiveProfileIndex k) := h_nonempty_index
    exact Fintype.card_pos (α := ActiveProfileIndex k)
  have h_profile_pos : ∀ j, 0 < ActiveProfile k j := by
    intro j
    dsimp [ActiveProfile]
    have h := (ActiveProfileReindex k j).2
    exact h
  have h_labelCard_pos : ∀ j, 0 < ActiveLabelCard labelCard k j := by
    intro j
    dsimp [ActiveLabelCard]
    exact hlabelCard _
  have h_singleton : s = 1 → (∀ i, 0 < k i) ∧ Fintype.card (ActiveProfileIndex k) = 1 := by
    intro hs
    have h_unique : ∀ (i j : Fin s), i = j := by
      have : Subsingleton (Fin s) := by
        rw [hs]
        infer_instance
      exact fun i j => Subsingleton.elim i j
    have h_all_pos : ∀ i : Fin s, 0 < k i := by
      intro i
      have h_exists : Nonempty (ActiveProfileIndex k) := h_nonempty_index
      rcases h_exists with ⟨⟨i0, hi0⟩⟩
      have hi0_eq : i0 = i := h_unique i0 i
      rw [hi0_eq] at hi0
      exact hi0
    have h_card_one : Fintype.card (ActiveProfileIndex k) = 1 := by
      have h_card_fin : Fintype.card (Fin s) = s := Fintype.card_fin s
      -- Since all k i > 0, every i is in ActiveProfileIndex k
      -- So the subtype has the same cardinality as Fin s
      have h_equiv : ActiveProfileIndex k ≃ Fin s := by
        refine
          { toFun := fun x => x.1
            invFun := fun x => ⟨x, h_all_pos x⟩
            left_inv := by intro x; rfl
            right_inv := by intro x; rfl }
      have h_card_eq : Fintype.card (ActiveProfileIndex k) = Fintype.card (Fin s) :=
        Fintype.card_congr h_equiv
      rw [h_card_eq, h_card_fin, hs]
    exact ⟨h_all_pos, h_card_one⟩
  have h_labelCard_one : (∀ i, labelCard i = 1) → ∀ j, ActiveLabelCard labelCard k j = 1 := by
    intro h_all_one j
    dsimp [ActiveLabelCard]
    have h := h_all_one (ActiveProfileReindex k j).1
    rw [h]
  exact ⟨h_card_pos, h_profile_pos, h_labelCard_pos, h_singleton, h_labelCard_one⟩