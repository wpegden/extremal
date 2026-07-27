import Tablet.IsProfile
import Tablet.LabelFamily

-- [TABLET NODE: ProfileProjection]
theorem ProfileProjection {F : Type} [Field F] {s n t : Nat}
    (L : LabelFamily F s) (f : Fin t → Fin n) (hf : Function.Injective f)
    (x : Fin n → F) (k : Fin s → Nat) (hx : IsProfile L k x) :
    ∃ k' : Fin s → Nat,
      (∀ i, k' i ≤ k i) ∧ IsProfile L k' (fun j => x (f j)) := by
-- BODY
  classical
  let k' : Fin s → Nat := fun i =>
    (Finset.univ.filter fun j : Fin t => x (f j) ∈ L.labels i).card
  refine ⟨k', ?_, ?_⟩
  · intro i
    have hA := hx.1 i
    have h_sub : Finset.image f (Finset.univ.filter fun j : Fin t => x (f j) ∈ L.labels i) ⊆
                 Finset.univ.filter fun j : Fin n => x j ∈ L.labels i := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      rcases Finset.mem_filter.mp hj with ⟨_, hx_in⟩
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, hx_in⟩
    have h_card_image : (Finset.image f (Finset.univ.filter fun j : Fin t => x (f j) ∈ L.labels i)).card =
                        (Finset.univ.filter fun j : Fin t => x (f j) ∈ L.labels i).card :=
      Finset.card_image_of_injective _ hf
    have h_card_le : (Finset.image f (Finset.univ.filter fun j : Fin t => x (f j) ∈ L.labels i)).card ≤
                      (Finset.univ.filter fun j : Fin n => x j ∈ L.labels i).card :=
      Finset.card_le_card h_sub
    calc
      k' i = (Finset.univ.filter fun j : Fin t => x (f j) ∈ L.labels i).card := rfl
      _ = (Finset.image f (Finset.univ.filter fun j : Fin t => x (f j) ∈ L.labels i)).card := by rw [h_card_image]
      _ ≤ (Finset.univ.filter fun j : Fin n => x j ∈ L.labels i).card := h_card_le
      _ = k i := hA
  · refine ⟨?_, ?_⟩
    · intro i
      rfl
    · intro j
      exact hx.2 (f j)