import Tablet.Preamble
import Mathlib.Data.Set.Card

-- [TABLET NODE: NonzeroDotProductCount]
theorem NonzeroDotProductCount
    (F : Type) [Field F] [Fintype F] (n : Nat)
    (u : Fin n → F) (hu : ∀ j, u j ≠ 0) (β : F) :
    (β = 0 →
      (Fintype.card F : Int) *
          (Set.ncard {x : Fin n → F |
            (∀ j, x j ≠ 0) ∧ ∑ j, u j * x j = β} : Int) =
        ((Fintype.card F : Int) - 1) ^ n +
          (-1 : Int) ^ n * ((Fintype.card F : Int) - 1)) ∧
      (β ≠ 0 →
        (Fintype.card F : Int) *
            (Set.ncard {x : Fin n → F |
              (∀ j, x j ≠ 0) ∧ ∑ j, u j * x j = β} : Int) =
          ((Fintype.card F : Int) - 1) ^ n +
            (-1 : Int) ^ (n + 1)) := by
-- BODY
  classical
  induction n generalizing β with
  | zero =>
      constructor
      · intro hβ
        subst β
        simp
      · intro hβ
        have h0β : (0 : F) ≠ β := Ne.symm hβ
        simp [h0β]
  | succ n ih =>
      let v : Fin n → F := Fin.tail u
      have hv : ∀ j, v j ≠ 0 := fun j => hu j.succ
      let S : Set (Fin (n + 1) → F) :=
        {x | (∀ j, x j ≠ 0) ∧ ∑ j, u j * x j = β}
      let B : Set (Fin n → F) :=
        {y | (∀ j, y j ≠ 0) ∧ ∑ j, v j * y j = β}
      let G : Set (Fin n → F) :=
        {y | (∀ j, y j ≠ 0) ∧ ∑ j, v j * y j ≠ β}
      let N : Set (Fin n → F) := {y | ∀ j, y j ≠ 0}
      let extend (y : Fin n → F) : Fin (n + 1) → F :=
        Fin.cons ((β - ∑ j, v j * y j) / u 0) y
      have extend_sum (y : Fin n → F) :
          ∑ j, u j * extend y j = β := by
        simp only [Fin.sum_univ_succ, extend, Fin.cons_zero, Fin.cons_succ]
        change u 0 * ((β - ∑ j, v j * y j) / u 0) +
            ∑ j, v j * y j = β
        field_simp [hu 0]
        ring
      have extend_head_ne (y : Fin n → F)
          (hy : ∑ j, v j * y j ≠ β) :
          extend y 0 ≠ 0 := by
        simp only [extend, Fin.cons_zero]
        exact div_ne_zero (sub_ne_zero.mpr (Ne.symm hy)) (hu 0)
      let e : S ≃ G := {
        toFun x :=
          ⟨Fin.tail x.1, (by
            refine ⟨fun j => x.2.1 j.succ, ?_⟩
            intro htail
            change ∑ j, v j * x.1 j.succ = β at htail
            have hxsum := x.2.2
            rw [Fin.sum_univ_succ] at hxsum
            change u 0 * x.1 0 + ∑ j, v j * x.1 j.succ = β at hxsum
            rw [htail] at hxsum
            have : u 0 * x.1 0 = 0 := by
              simpa only [add_eq_right] using hxsum
            exact (mul_ne_zero (hu 0) (x.2.1 0)) this)⟩
        invFun y :=
          ⟨extend y.1, (by
            refine ⟨?_, extend_sum y.1⟩
            intro j
            refine Fin.cases (extend_head_ne y.1 y.2.2) ?_ j
            intro k
            simpa only [extend, Fin.cons_succ] using y.2.1 k)⟩
        left_inv x := by
          apply Subtype.ext
          have hxsum := x.2.2
          rw [Fin.sum_univ_succ] at hxsum
          change u 0 * x.1 0 + ∑ j, v j * x.1 j.succ = β at hxsum
          have hhead :
              (β - ∑ j, v j * x.1 j.succ) / u 0 = x.1 0 := by
            apply (div_eq_iff (hu 0)).2
            rw [← hxsum]
            ring
          simpa only [extend, Fin.tail, hhead] using Fin.cons_self_tail x.1
        right_inv y := by
          apply Subtype.ext
          simp only [extend, Fin.tail_cons]
      }
      have hSB : S.ncard + B.ncard = N.ncard := by
        have hSG : S.ncard = G.ncard := Set.ncard_congr' e
        have hdisjoint : Disjoint G B := by
          rw [Set.disjoint_left]
          intro y hyG hyB
          exact hyG.2 hyB.2
        have hunion : G ∪ B = N := by
          ext y
          simp only [Set.mem_union, Set.mem_setOf_eq, G, B, N]
          tauto
        rw [hSG, ← Set.ncard_union_eq hdisjoint, hunion]
      have hN : N.ncard = (Fintype.card F - 1) ^ n := by
        let neEquiv : N ≃ (Fin n → {a : F // a ≠ 0}) := {
          toFun y j := ⟨y.1 j, y.2 j⟩
          invFun y := ⟨fun j => (y j).1, fun j => (y j).2⟩
          left_inv y := by ext; rfl
          right_inv y := by ext; rfl
        }
        calc
          N.ncard = Nat.card N := rfl
          _ = Nat.card (Fin n → {a : F // a ≠ 0}) :=
            Nat.card_congr neEquiv
          _ = (Fintype.card F - 1) ^ n := by
            rw [Nat.card_eq_fintype_card, Fintype.card_pi]
            simp
      have recurrence :
          S.ncard + B.ncard = (Fintype.card F - 1) ^ n := hSB.trans hN
      have hcard : 1 ≤ Fintype.card F := Fintype.card_pos
      have hcast :
          ((Fintype.card F - 1 : Nat) : Int) =
            (Fintype.card F : Int) - 1 := by
        rw [Nat.cast_sub hcard]
        norm_num
      have recurrenceInt :
          (S.ncard : Int) + (B.ncard : Int) =
            ((Fintype.card F : Int) - 1) ^ n := by
        rw [← hcast, ← Nat.cast_pow, ← Nat.cast_add]
        exact congrArg (fun z : Nat => (z : Int)) recurrence
      constructor
      · intro hβ
        subst β
        have hB := (ih v hv 0).1 rfl
        change
          (Fintype.card F : Int) * (B.ncard : Int) =
            ((Fintype.card F : Int) - 1) ^ n +
              (-1 : Int) ^ n * ((Fintype.card F : Int) - 1) at hB
        change
          (Fintype.card F : Int) * (S.ncard : Int) =
            ((Fintype.card F : Int) - 1) ^ (n + 1) +
              (-1 : Int) ^ (n + 1) *
                ((Fintype.card F : Int) - 1)
        calc
          (Fintype.card F : Int) * (S.ncard : Int) =
              (Fintype.card F : Int) *
                  ((S.ncard : Int) + (B.ncard : Int)) -
                (Fintype.card F : Int) * (B.ncard : Int) := by ring
          _ = (Fintype.card F : Int) *
                  ((Fintype.card F : Int) - 1) ^ n -
                (((Fintype.card F : Int) - 1) ^ n +
                  (-1 : Int) ^ n *
                    ((Fintype.card F : Int) - 1)) := by
              rw [recurrenceInt, hB]
          _ = ((Fintype.card F : Int) - 1) ^ (n + 1) +
                (-1 : Int) ^ (n + 1) *
                  ((Fintype.card F : Int) - 1) := by
              simp only [pow_succ]
              ring
      · intro hβ
        have hB := (ih v hv β).2 hβ
        change
          (Fintype.card F : Int) * (B.ncard : Int) =
            ((Fintype.card F : Int) - 1) ^ n +
              (-1 : Int) ^ (n + 1) at hB
        change
          (Fintype.card F : Int) * (S.ncard : Int) =
            ((Fintype.card F : Int) - 1) ^ (n + 1) +
              (-1 : Int) ^ (n + 1 + 1)
        calc
          (Fintype.card F : Int) * (S.ncard : Int) =
              (Fintype.card F : Int) *
                  ((S.ncard : Int) + (B.ncard : Int)) -
                (Fintype.card F : Int) * (B.ncard : Int) := by ring
          _ = (Fintype.card F : Int) *
                  ((Fintype.card F : Int) - 1) ^ n -
                (((Fintype.card F : Int) - 1) ^ n +
                  (-1 : Int) ^ (n + 1)) := by
              rw [recurrenceInt, hB]
          _ = ((Fintype.card F : Int) - 1) ^ (n + 1) +
                (-1 : Int) ^ (n + 1 + 1) := by
              simp only [pow_succ]
              ring
