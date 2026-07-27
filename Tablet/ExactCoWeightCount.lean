import Tablet.CoWeight
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.DFinsupp.Defs
import Mathlib.Data.Fintype.Powerset

-- [TABLET NODE: ExactCoWeightCount]
theorem ExactCoWeightCount (F : Type) [Field F] [Fintype F]
    (n k : Nat) :
    Set.ncard {x : Fin n → F | CoWeight x = k} =
      n.choose k * (Fintype.card F - 1) ^ (n - k) := by
-- BODY
  classical
  by_cases hkn : k ≤ n
  · let e₀ :
        (Fin n → F) ≃
          Σ s : Finset (Fin n), ∀ _i : s, {a : F // a ≠ 0} :=
      (@DFinsupp.equivFunOnFintype (Fin n) (fun _ => F) _ _).symm.trans
        DFinsupp.sigmaFinsetFunEquiv
    have hsupp (x : Fin n → F) :
        (e₀ x).1 = Finset.univ.filter fun i => x i ≠ 0 := by
      ext i
      simp only [e₀, Equiv.trans_apply, DFinsupp.sigmaFinsetFunEquiv_apply_fst,
        Finset.mem_filter, Finset.mem_univ, true_and, DFinsupp.mem_support_iff]
      change x i ≠ 0 ↔ x i ≠ 0
      rfl
    have hsum (x : Fin n → F) :
        CoWeight x + (e₀ x).1.card = n := by
      rw [hsupp]
      unfold CoWeight
      simpa using
        (Finset.card_filter_add_card_filter_not
          (s := Finset.univ) (fun i : Fin n => x i = 0))
    have hprop (x : Fin n → F) :
        CoWeight x = k ↔ (e₀ x).1.card = n - k := by
      have := hsum x
      omega
    let e :
        {x : Fin n → F // CoWeight x = k} ≃
          Σ s : {s : Finset (Fin n) // s.card = n - k},
            ∀ _i : s.1, {a : F // a ≠ 0} :=
      (e₀.subtypeEquiv hprop).trans
        (Equiv.subtypeSigmaEquiv
          (fun s : Finset (Fin n) => ∀ _i : s, {a : F // a ≠ 0})
          (fun s => s.card = n - k))
    calc
      Set.ncard {x : Fin n → F | CoWeight x = k} =
          Nat.card {x : Fin n → F // CoWeight x = k} := by
            exact (Nat.card_coe_set_eq
              {x : Fin n → F | CoWeight x = k}).symm
      _ = Fintype.card {x : Fin n → F // CoWeight x = k} :=
        Nat.card_eq_fintype_card
      _ = Fintype.card
          (Σ s : {s : Finset (Fin n) // s.card = n - k},
            ∀ _i : s.1, {a : F // a ≠ 0}) :=
        Fintype.card_congr e
      _ = n.choose (n - k) * (Fintype.card F - 1) ^ (n - k) := by
        have hcard
            (s : {s : Finset (Fin n) // s.card = n - k}) :
            Fintype.card (∀ _i : s.1, {a : F // a ≠ 0}) =
              (Fintype.card F - 1) ^ (n - k) := by
          rw [Fintype.card_pi]
          simp [Fintype.card_subtype_compl, s.prop]
        rw [Fintype.card_sigma]
        simp_rw [hcard]
        simp [Fintype.card_finset_len]
      _ = n.choose k * (Fintype.card F - 1) ^ (n - k) := by
        rw [Nat.choose_symm hkn]
  · have hnk : n < k := Nat.lt_of_not_ge hkn
    have hempty : {x : Fin n → F | CoWeight x = k} = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hx
      have hle : CoWeight x ≤ n := by
        unfold CoWeight
        simpa using
          (Finset.card_le_card
            (Finset.filter_subset (s := Finset.univ)
              (p := fun i : Fin n => x i = 0)))
      omega
    rw [hempty, Set.ncard_empty, Nat.choose_eq_zero_of_lt hnk, zero_mul]
