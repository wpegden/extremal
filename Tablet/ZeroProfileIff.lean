import Tablet.IsProfile
import Tablet.LabelFamily
import Mathlib.Tactic

-- [TABLET NODE: ZeroProfileIff]
theorem ZeroProfileIff
    {F : Type} [Zero F] {s n : Nat}
    (L : LabelFamily F s) (x : Fin n → F) :
    IsProfile L (fun _ => 0) x ↔ x = 0 := by
-- BODY
  classical
  constructor
  · intro hx
    funext j
    rcases hx.2 j with hzero | ⟨i, hi⟩
    · exact hzero
    · have hj :
          j ∈ Finset.univ.filter fun a => x a ∈ L.labels i := by
        simp [hi]
      have hpos :
          0 <
            (Finset.univ.filter fun a => x a ∈ L.labels i).card :=
        Finset.card_pos.mpr ⟨j, hj⟩
      have hcount :
          (Finset.univ.filter fun a => x a ∈ L.labels i).card = 0 := by
        simpa using hx.1 i
      omega
  · intro hx
    subst x
    constructor
    · intro i
      simp [L.zero_not_mem i]
    · intro j
      simp
