import Tablet.IsProfile
import Tablet.LabelFamily
import Tablet.LabelProduct
import Tablet.ProfileMultinomial
import Tablet.DependentFunctionFiberCount
import Mathlib.Data.Set.Card

open scoped BigOperators

-- [TABLET NODE: ExactProfileCount]
theorem ExactProfileCount {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (n : Nat) (k : Fin s → Nat) :
    Set.ncard {x : Fin n → F | IsProfile L k x} =
      ProfileMultinomial n k * LabelProduct L k := by
-- BODY
  classical
  by_cases hfit : ∑ i, k i ≤ n
  · let B : Option (Fin s) → Type :=
      fun o =>
        match o with
        | none => PUnit
        | some i => {a : F // a ∈ L.labels i}
    letI (o : Option (Fin s)) : Fintype (B o) := by
      cases o with
      | none =>
          dsimp [B]
          infer_instance
      | some i =>
          dsimp [B]
          infer_instance
    let k' : Option (Fin s) → Nat :=
      fun o =>
        match o with
        | none => n - ∑ i, k i
        | some i => k i
    have hk'sum : ∑ o, k' o = n := by
      simp only [Fintype.sum_option, k']
      omega
    let value : (Σ o, B o) → F :=
      fun z =>
        match z with
        | ⟨none, _⟩ => 0
        | ⟨some _, a⟩ => a.1
    have hvalue_mem (z : Σ o, B o) (i : Fin s) :
        value z ∈ L.labels i ↔ z.1 = some i := by
      rcases z with ⟨o, z⟩
      cases o with
      | none =>
          simp [value, L.zero_not_mem i]
      | some j =>
          simp only [value, Option.some.injEq]
          change (z : F) ∈ L.labels i ↔ j = i
          by_cases hji : j = i
          · subst i
            constructor
            · intro _
              rfl
            · intro _
              exact z.2
          · constructor
            · intro hz
              exact (Finset.disjoint_left.mp
                (L.pairwise_disjoint hji) z.2 hz).elim
            · intro h
              exact (hji h).elim
    have hvalue_injective : Function.Injective value := by
      rintro ⟨o, a⟩ ⟨p, b⟩ hab
      cases o with
      | none =>
          cases p with
          | none =>
              cases a
              cases b
              rfl
          | some j =>
              change 0 = (b : F) at hab
              exfalso
              exact L.zero_not_mem j (hab.symm ▸ b.2)
      | some i =>
          cases p with
          | none =>
              change (a : F) = 0 at hab
              exfalso
              exact L.zero_not_mem i (hab ▸ a.2)
          | some j =>
              change (a : F) = (b : F) at hab
              have hij : i = j := by
                by_contra hij
                exact Finset.disjoint_left.mp
                  (L.pairwise_disjoint hij) a.2
                  (hab.symm ▸ b.2)
              subst j
              have hab' : a = b := Subtype.ext hab
              subst b
              rfl
    let Source :=
      {f : Fin n → Σ o, B o //
        ∀ o,
          (Finset.univ.filter fun j => (f j).1 = o).card = k' o}
    let Target := {x : Fin n → F // IsProfile L k x}
    let decode : Source → Target :=
      fun f =>
        ⟨fun j => value (f.1 j), by
          unfold IsProfile
          constructor
          · intro i
            simpa only [hvalue_mem] using f.2 (some i)
          · intro j
            rcases h : f.1 j with ⟨o, a⟩
            cases o with
            | none =>
                left
                change value (f.1 j) = 0
                rw [h]
            | some i =>
                right
                refine ⟨i, ?_⟩
                change value (f.1 j) ∈ L.labels i
                rw [h]
                exact a.2⟩
    have hdecode_bijective : Function.Bijective decode := by
      constructor
      · intro f g hfg
        apply Subtype.ext
        funext j
        apply hvalue_injective
        exact congrFun (congrArg Subtype.val hfg) j
      · intro x
        have hexists (j : Fin n) :
            ∃ z : Σ o, B o, value z = x.1 j := by
          rcases x.2.2 j with hx0 | ⟨i, hi⟩
          · exact ⟨⟨none, PUnit.unit⟩, hx0.symm⟩
          · exact ⟨⟨some i, ⟨x.1 j, hi⟩⟩, rfl⟩
        let lift : Fin n → Σ o, B o :=
          fun j => Classical.choose (hexists j)
        have hlift (j : Fin n) : value (lift j) = x.1 j :=
          Classical.choose_spec (hexists j)
        have hsome (i : Fin s) :
            (Finset.univ.filter fun j =>
              (lift j).1 = some i).card = k i := by
          rw [← x.2.1 i]
          congr 1
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hvalue_mem (lift j) i, hlift j]
        have htotal :
            (Finset.univ.filter fun j => (lift j).1 = none).card +
                ∑ i, (Finset.univ.filter fun j =>
                  (lift j).1 = some i).card =
              n := by
          have hfiber :=
            Finset.sum_card_fiberwise_eq_card_filter
              (Finset.univ : Finset (Fin n))
              (Finset.univ : Finset (Option (Fin s)))
              (fun j => (lift j).1)
          simpa only [Fintype.sum_option, Finset.mem_univ,
            Finset.filter_true, Finset.card_univ,
            Fintype.card_fin] using hfiber
        have hnone :
            (Finset.univ.filter fun j => (lift j).1 = none).card =
              n - ∑ i, k i := by
          simp_rw [hsome] at htotal
          omega
        refine ⟨⟨lift, ?_⟩, ?_⟩
        · intro o
          cases o with
          | none => exact hnone
          | some i => exact hsome i
        · apply Subtype.ext
          funext j
          exact hlift j
    let e : Source ≃ Target :=
      Equiv.ofBijective decode hdecode_bijective
    calc
      Set.ncard {x : Fin n → F | IsProfile L k x} =
          Nat.card Target :=
        (Nat.card_coe_set_eq
          {x : Fin n → F | IsProfile L k x}).symm
      _ = Nat.card Source := Nat.card_congr e.symm
      _ = Fintype.card Source := Nat.card_eq_fintype_card
      _ = Nat.multinomial Finset.univ k' *
          ∏ o, (Fintype.card (B o)) ^ k' o :=
        DependentFunctionFiberCount B k' (by simpa using hk'sum)
      _ = ProfileMultinomial n k * LabelProduct L k := by
        simp only [ProfileMultinomial, hfit, if_true, LabelProduct]
        congr 1
        simp [B, k']
  · have hsum_le (x : Fin n → F) (hx : IsProfile L k x) :
        ∑ i, k i ≤ n := by
      let A : Fin s → Finset (Fin n) :=
        fun i => Finset.univ.filter fun j => x j ∈ L.labels i
      have hpairwise :
          ((Finset.univ : Finset (Fin s)) :
            Set (Fin s)).PairwiseDisjoint A := by
        intro i _ j _ hij
        change Disjoint (A i) (A j)
        rw [Finset.disjoint_left]
        intro a hai haj
        exact Finset.disjoint_left.mp
          (L.pairwise_disjoint hij)
          (Finset.mem_filter.mp hai).2
          (Finset.mem_filter.mp haj).2
      calc
        ∑ i, k i = ∑ i, (A i).card := by
          apply Finset.sum_congr rfl
          intro i _
          exact (hx.1 i).symm
        _ = (Finset.univ.biUnion A).card := by
          rw [Finset.card_biUnion hpairwise]
        _ ≤ Finset.univ.card :=
          Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    have hempty : {x : Fin n → F | IsProfile L k x} = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hx
      exact hfit (hsum_le x hx)
    rw [hempty, Set.ncard_empty]
    simp [ProfileMultinomial, hfit]
