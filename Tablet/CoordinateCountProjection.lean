import Tablet.CoWeight
import Mathlib.Data.Set.Card

-- [TABLET NODE: CoordinateCountProjection]
theorem CoordinateCountProjection {F : Type} [Field F] {n t : Nat}
    (f : Fin t → Fin n) (hf : Function.Injective f) (x : Fin n → F) :
    (Function.support (fun j => x (f j))).ncard ≤
        (Function.support x).ncard ∧
      CoWeight (fun j => x (f j)) ≤ CoWeight x := by
-- BODY
  classical
  have h_support : (Function.support (fun j => x (f j))).ncard ≤ (Function.support x).ncard := by
    have h_subset : f '' Function.support (fun j => x (f j)) ⊆ Function.support x := by
      intro y hy
      rcases hy with ⟨j, hj, rfl⟩
      exact hj
    have h_finite : (Function.support x).Finite := Set.toFinite _
    have h_card_image : (f '' Function.support (fun j => x (f j))).ncard =
        (Function.support (fun j => x (f j))).ncard :=
      Set.ncard_image_of_injective _ hf
    calc
      (Function.support (fun j => x (f j))).ncard = (f '' Function.support (fun j => x (f j))).ncard := by
        rw [h_card_image]
      _ ≤ (Function.support x).ncard := Set.ncard_le_ncard h_subset h_finite
  have h_cow : CoWeight (fun j => x (f j)) ≤ CoWeight x := by
    unfold CoWeight
    let A := Finset.univ.filter fun j : Fin t => x (f j) = 0
    let B := Finset.univ.filter fun i : Fin n => x i = 0
    have h_image_subset : Finset.image f A ⊆ B := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
      rw [Finset.mem_filter] at hj
      rcases hj with ⟨hj_univ, hj_zero⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hj_zero⟩
    have h_card_image : (Finset.image f A).card = A.card :=
      Finset.card_image_of_injective _ hf
    have h_card_le : A.card ≤ B.card := by
      calc
        A.card = (Finset.image f A).card := by rw [h_card_image]
        _ ≤ B.card := Finset.card_le_card h_image_subset
    simpa [A, B] using h_card_le
  exact And.intro h_support h_cow