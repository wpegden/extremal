import Tablet.CoWeight
import Tablet.CoWeightLayerSize
import Tablet.HyperplaneCorrection
import Tablet.NonzeroDotProductCount
import Mathlib.Data.Set.Card

set_option maxHeartbeats 1000000

-- [TABLET NODE: ExactHyperplaneCoWeightCount]
theorem ExactHyperplaneCoWeightCount
    (F : Type) [Field F] [Fintype F] (r k : Nat) (hk : k ≤ r)
    (v : Fin r → F) :
    let i := Set.ncard {j : Fin r | v j ≠ 0}
    (Fintype.card F : Int) *
        (Set.ncard {x : Fin r → F |
          CoWeight x = k ∧ ∑ j, v j * x j = 0} : Int) =
      (CoWeightLayerSize (Fintype.card F) r k : Int) +
        HyperplaneCorrection (Fintype.card F) r k i := by
-- BODY
  classical
  dsimp only
  let V : Finset (Fin r) := Finset.univ.filter fun j => v j ≠ 0
  have hVcard :
      V.card = Set.ncard {j : Fin r | v j ≠ 0} := by
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext j
    simp [V]
  let P := {S : Finset (Fin r) // S.card = k}
  let D0 :=
    {x : Fin r → F // ∑ j, v j * x j = 0}
  let zeroSet (x : Fin r → F) :=
    Finset.univ.filter fun j => x j = 0
  let X (S : P) :=
    {x : D0 // zeroSet x.1 = S.1}
  let H :=
    {x : Fin r → F //
      CoWeight x = k ∧ ∑ j, v j * x j = 0}
  let nestedEquiv : H ≃ {x : D0 // CoWeight x.1 = k} := {
    toFun x := ⟨⟨x.1, x.2.2⟩, x.2.1⟩
    invFun x := ⟨x.1.1, x.2, x.1.2⟩
    left_inv x := by rfl
    right_inv x := by rfl
  }
  have hzero (x : D0) :
      CoWeight x.1 = k ↔ (zeroSet x.1).card = k := by
    rfl
  let totalEquiv : H ≃ Σ S : P, X S :=
    nestedEquiv.trans
      (Equiv.sigmaSubtypeFiberEquivSubtype
        (fun x : D0 => zeroSet x.1) hzero).symm
  have htotal :
      Set.ncard {x : Fin r → F |
          CoWeight x = k ∧ ∑ j, v j * x j = 0} =
        ∑ S : P, Fintype.card (X S) := by
    calc
      Set.ncard {x : Fin r → F |
          CoWeight x = k ∧ ∑ j, v j * x j = 0} =
          Nat.card H := by
            exact (Nat.card_coe_set_eq
              {x : Fin r → F |
                CoWeight x = k ∧ ∑ j, v j * x j = 0}).symm
      _ = Fintype.card H := Nat.card_eq_fintype_card
      _ = Fintype.card (Σ S : P, X S) :=
        Fintype.card_congr totalEquiv
      _ = ∑ S : P, Fintype.card (X S) := Fintype.card_sigma
  let T (S : P) : Finset (Fin r) := V \ S.1
  let U (S : P) : Finset (Fin r) :=
    Finset.univ \ (V ∪ S.1)
  let Dot (S : P) :=
    {a : T S → F //
      (∀ j, a j ≠ 0) ∧ ∑ j, v j.1 * a j = 0}
  let Free (S : P) := U S → {a : F // a ≠ 0}
  have hsum_support (S : P) (x : Fin r → F)
      (hx : ∀ j ∈ S.1, x j = 0) :
      (∑ j : T S, v j.1 * x j.1) = ∑ j, v j * x j := by
    calc
      (∑ j : T S, v j.1 * x j.1) =
          ∑ j ∈ T S, v j * x j :=
        (Finset.sum_subtype (T S) (fun _ => Iff.rfl)
          (fun j => v j * x j)).symm
      _ = ∑ j ∈ Finset.univ, v j * x j := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hjT
        by_cases hjV : j ∈ V
        · have hjS : j ∈ S.1 := by
            simp only [T, Finset.mem_sdiff, not_and, not_not] at hjT
            exact hjT hjV
          rw [hx j hjS, mul_zero]
        · have hvj : v j = 0 := by
            simpa [V] using hjV
          rw [hvj, zero_mul]
      _ = ∑ j, v j * x j := by simp
  let assemble (S : P) (y : Dot S × Free S) (j : Fin r) : F :=
    if hjS : j ∈ S.1 then 0
    else if hjV : j ∈ V then
      y.1.1 ⟨j, Finset.mem_sdiff.mpr ⟨hjV, hjS⟩⟩
    else
      (y.2 ⟨j, by simp [U, hjS, hjV]⟩).1
  have assemble_zero_iff (S : P) (y : Dot S × Free S) (j : Fin r) :
      assemble S y j = 0 ↔ j ∈ S.1 := by
    by_cases hjS : j ∈ S.1
    · simp [assemble, hjS]
    · by_cases hjV : j ∈ V
      · simp [assemble, hjS, hjV, y.1.2.1]
      · simp [assemble, hjS, hjV, (y.2 ⟨j, by simp [U, hjS, hjV]⟩).2]
  have assemble_sum (S : P) (y : Dot S × Free S) :
      ∑ j, v j * assemble S y j = 0 := by
    calc
      ∑ j, v j * assemble S y j =
          ∑ j : T S, v j.1 * assemble S y j.1 :=
        (hsum_support S (assemble S y)
          (fun j hj => (assemble_zero_iff S y j).2 hj)).symm
      _ = ∑ j : T S, v j.1 * y.1.1 j := by
        apply Fintype.sum_congr
        intro j
        have hj := Finset.mem_sdiff.mp j.2
        simp [assemble, hj.1, hj.2]
      _ = 0 := y.1.2.2
  let fiberEquiv (S : P) : X S ≃ Dot S × Free S := {
    toFun x :=
      (⟨(fun j => x.1.1 j.1), by
          refine ⟨?_, ?_⟩
          · intro j hj
            have hjT := Finset.mem_sdiff.mp j.2
            have hz : x.1.1 j.1 = 0 ↔ j.1 ∈ S.1 := by
              have hm := Finset.ext_iff.mp x.2 j.1
              simpa [zeroSet] using hm
            exact hjT.2 (hz.mp hj)
          · exact (hsum_support S x.1.1 (fun j hj => by
              have hm := Finset.ext_iff.mp x.2 j
              have hz : x.1.1 j = 0 ↔ j ∈ S.1 := by
                simpa [zeroSet] using hm
              exact hz.mpr hj)).trans x.1.2⟩,
        fun j => ⟨x.1.1 j.1, by
          intro hj
          have hjU : j.1 ∉ S.1 := by
            have hju := (Finset.mem_sdiff.mp j.2).2
            exact fun h => hju (Finset.mem_union_right V h)
          have hz : x.1.1 j.1 = 0 ↔ j.1 ∈ S.1 := by
            have hm := Finset.ext_iff.mp x.2 j.1
            simpa [zeroSet] using hm
          exact hjU (hz.mp hj)⟩)
    invFun y :=
      ⟨⟨assemble S y, assemble_sum S y⟩, by
        ext j
        simpa [zeroSet] using assemble_zero_iff S y j⟩
    left_inv x := by
      apply Subtype.ext
      apply Subtype.ext
      funext j
      have hz : x.1.1 j = 0 ↔ j ∈ S.1 := by
        have hm := Finset.ext_iff.mp x.2 j
        simpa [zeroSet] using hm
      by_cases hjS : j ∈ S.1
      · simp [assemble, hjS, hz.mpr hjS]
      · by_cases hjV : j ∈ V
        · simp [assemble, hjS, hjV]
        · simp [assemble, hjS, hjV]
    right_inv y := by
      apply Prod.ext
      · apply Subtype.ext
        funext j
        have hj := Finset.mem_sdiff.mp j.2
        simp [assemble, hj.2, hj.1]
      · funext j
        apply Subtype.ext
        have hjS : j.1 ∉ S.1 := by
          have hju := (Finset.mem_sdiff.mp j.2).2
          exact fun h => hju (Finset.mem_union_right V h)
        have hjV : j.1 ∉ V := by
          have hju := (Finset.mem_sdiff.mp j.2).2
          exact fun h => hju (Finset.mem_union_left S.1 h)
        simp [assemble, hjS, hjV]
  }
  let eT (S : P) : T S ≃ Fin (T S).card :=
    (T S).equivFin
  let u (S : P) (j : Fin (T S).card) : F :=
    v ((eT S).symm j).1
  have hu (S : P) (j : Fin (T S).card) : u S j ≠ 0 := by
    have hjT := Finset.mem_sdiff.mp ((eT S).symm j).2
    simpa [u, V] using hjT.1
  let DotFin (S : P) :=
    {a : Fin (T S).card → F //
      (∀ j, a j ≠ 0) ∧ ∑ j, u S j * a j = 0}
  let dotEquiv (S : P) : Dot S ≃ DotFin S := {
    toFun a :=
      ⟨(fun j => a.1 ((eT S).symm j)), by
        refine ⟨fun j => a.2.1 ((eT S).symm j), ?_⟩
        calc
          ∑ j, u S j * a.1 ((eT S).symm j) =
              ∑ j, v j.1 * a.1 j := by
            symm
            apply Fintype.sum_equiv (eT S)
            intro j
            simp [u]
          _ = 0 := a.2.2⟩
    invFun a :=
      ⟨(fun j => a.1 (eT S j)), by
        refine ⟨fun j => a.2.1 (eT S j), ?_⟩
        calc
          ∑ j, v j.1 * a.1 (eT S j) =
              ∑ j, u S j * a.1 j := by
            apply Fintype.sum_equiv (eT S)
            intro j
            simp [u]
          _ = 0 := a.2.2⟩
    left_inv a := by
      apply Subtype.ext
      funext j
      simp
    right_inv a := by
      apply Subtype.ext
      funext j
      simp
  }
  have hdot (S : P) :
      (Fintype.card F : Int) * (Fintype.card (Dot S) : Int) =
        ((Fintype.card F : Int) - 1) ^ (T S).card +
          (-1 : Int) ^ (T S).card *
            ((Fintype.card F : Int) - 1) := by
    have h := (NonzeroDotProductCount F (T S).card (u S) (hu S) 0).1 rfl
    have hncard :
        Set.ncard {a : Fin (T S).card → F |
            (∀ j, a j ≠ 0) ∧ ∑ j, u S j * a j = 0} =
          Fintype.card (DotFin S) := by
      calc
        Set.ncard {a : Fin (T S).card → F |
            (∀ j, a j ≠ 0) ∧ ∑ j, u S j * a j = 0} =
            Nat.card (DotFin S) := by
              exact (Nat.card_coe_set_eq
                {a : Fin (T S).card → F |
                  (∀ j, a j ≠ 0) ∧ ∑ j, u S j * a j = 0}).symm
        _ = Fintype.card (DotFin S) := Nat.card_eq_fintype_card
    rw [hncard, ← Fintype.card_congr (dotEquiv S)] at h
    exact h
  have hfree (S : P) :
      Fintype.card (Free S) =
        (Fintype.card F - 1) ^ (U S).card := by
    rw [Fintype.card_pi]
    simp
  have hxcard (S : P) :
      Fintype.card (X S) =
        Fintype.card (Dot S) *
          (Fintype.card F - 1) ^ (U S).card := by
    rw [Fintype.card_congr (fiberEquiv S), Fintype.card_prod, hfree]
  have hqpos : 1 ≤ Fintype.card F := Fintype.card_pos
  have hcastSub :
      ((Fintype.card F - 1 : Nat) : Int) =
        (Fintype.card F : Int) - 1 := by
    rw [Nat.cast_sub hqpos]
    norm_num
  have hfiberRaw (S : P) :
      (Fintype.card F : Int) * (Fintype.card (X S) : Int) =
        ((Fintype.card F : Int) - 1) ^ ((T S).card + (U S).card) +
          (-1 : Int) ^ (T S).card *
            ((Fintype.card F : Int) - 1) ^ ((U S).card + 1) := by
    rw [hxcard, Nat.cast_mul, Nat.cast_pow, hcastSub]
    rw [← mul_assoc, hdot]
    simp only [add_mul, pow_add, pow_one]
    ring
  have hVle : V.card ≤ r := by
    simpa using
      (Finset.card_le_card
        (show V ⊆ (Finset.univ : Finset (Fin r)) from Finset.subset_univ V))
  have hTU (S : P) :
      (T S).card + (U S).card = r - k := by
    have hdisjoint : Disjoint (T S) (U S) := by
      rw [Finset.disjoint_left]
      intro j hjT hjU
      have hjT' := Finset.mem_sdiff.mp hjT
      have hjU' := Finset.mem_sdiff.mp hjU
      exact hjU'.2 (Finset.mem_union_left S.1 hjT'.1)
    have hunion :
        T S ∪ U S = Finset.univ \ S.1 := by
      ext j
      simp only [T, U, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      tauto
    calc
      (T S).card + (U S).card = (T S ∪ U S).card :=
        (Finset.card_union_of_disjoint hdisjoint).symm
      _ = (Finset.univ \ S.1).card := by rw [hunion]
      _ = r - k := by
        rw [Finset.card_sdiff]
        simp [S.2]
  have hTcard (S : P) :
      (T S).card = V.card - (S.1 ∩ V).card := by
    simp [T, Finset.card_sdiff]
  have hsle (S : P) : (S.1 ∩ V).card ≤ V.card :=
    Finset.card_le_card (Finset.inter_subset_right)
  have hguard (S : P) :
      V.card + k ≤ r + 1 + (S.1 ∩ V).card := by
    have h := hTU S
    rw [hTcard S] at h
    have := hsle S
    omega
  have hUexp (S : P) :
      (U S).card + 1 =
        r + 1 + (S.1 ∩ V).card - V.card - k := by
    have h := hTU S
    rw [hTcard S] at h
    have hs := hsle S
    omega
  have hsign (S : P) :
      (-1 : Int) ^ (T S).card =
        (-1 : Int) ^ (V.card + (S.1 ∩ V).card) := by
    rw [hTcard S]
    have hs := hsle S
    have hexp :
        (V.card - (S.1 ∩ V).card) +
            2 * (S.1 ∩ V).card =
          V.card + (S.1 ∩ V).card := by
      omega
    rw [← hexp, pow_add]
    have heven :
        (-1 : Int) ^ (2 * (S.1 ∩ V).card) = 1 := by
      rw [show 2 * (S.1 ∩ V).card =
          2 * (S.1 ∩ V).card from rfl, pow_mul]
      norm_num
    rw [heven, mul_one]
  have hfiber (S : P) :
      (Fintype.card F : Int) * (Fintype.card (X S) : Int) =
        ((Fintype.card F : Int) - 1) ^ (r - k) +
          (-1 : Int) ^ (V.card + (S.1 ∩ V).card) *
            ((Fintype.card F : Int) - 1) ^
              (r + 1 + (S.1 ∩ V).card - V.card - k) := by
    rw [hfiberRaw S, hTU S, hsign S, hUexp S]
  have hsumFiber :
      (Fintype.card F : Int) *
          (Set.ncard {x : Fin r → F |
            CoWeight x = k ∧ ∑ j, v j * x j = 0} : Int) =
        ∑ S : P,
          (((Fintype.card F : Int) - 1) ^ (r - k) +
            (-1 : Int) ^ (V.card + (S.1 ∩ V).card) *
              ((Fintype.card F : Int) - 1) ^
                (r + 1 + (S.1 ∩ V).card - V.card - k)) := by
    rw [htotal, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    exact hfiber S
  have hPcard : Fintype.card P = r.choose k := by
    simp [P, Fintype.card_finset_len]
  have hbase :
      (Fintype.card P : Int) *
          ((Fintype.card F : Int) - 1) ^ (r - k) =
        (CoWeightLayerSize (Fintype.card F) r k : Int) := by
    rw [hPcard]
    simp [CoWeightLayerSize, Nat.cast_mul, Nat.cast_pow, hcastSub]
  let g (S : P) : Fin (k + 1) :=
    ⟨(S.1 ∩ V).card, by
      have hle : (S.1 ∩ V).card ≤ S.1.card :=
        Finset.card_le_card Finset.inter_subset_left
      rw [S.2] at hle
      omega⟩
  let SV := {j : Fin r // j ∈ V}
  let SNV := {j : Fin r // j ∉ V}
  let PA (s : Fin (k + 1)) :=
    {A : Finset SV // A.card = s.1}
  let PB (s : Fin (k + 1)) :=
    {B : Finset SNV // B.card = k - s.1}
  have hsubVCard (S : P) :
      (S.1.subtype fun j => j ∈ V).card =
        (S.1 ∩ V).card := by
    rw [← Finset.card_map (Function.Embedding.subtype fun j => j ∈ V)]
    congr 1
    ext j
    simp [Finset.subtype]
  have hsubNVCard (S : P) :
      (S.1.subtype fun j => j ∉ V).card =
        k - (S.1 ∩ V).card := by
    have hpartition :
        (S.1.subtype fun j => j ∈ V).card +
            (S.1.subtype fun j => j ∉ V).card =
          S.1.card := by
      simpa [Finset.subtype] using
        (Finset.card_filter_add_card_filter_not
          (s := S.1) (fun j => j ∈ V))
    rw [hsubVCard S, S.2] at hpartition
    omega
  let merge (s : Fin (k + 1)) (z : PA s × PB s) :
      Finset (Fin r) :=
    z.1.1.map (Function.Embedding.subtype fun j => j ∈ V) ∪
      z.2.1.map (Function.Embedding.subtype fun j => j ∉ V)
  have merge_card (s : Fin (k + 1)) (z : PA s × PB s) :
      (merge s z).card = k := by
    have hdisjoint :
        Disjoint
          (z.1.1.map (Function.Embedding.subtype fun j => j ∈ V))
          (z.2.1.map (Function.Embedding.subtype fun j => j ∉ V)) := by
      rw [Finset.disjoint_left]
      intro j hjA hjB
      simp only [Finset.mem_map] at hjA hjB
      obtain ⟨a, _, rfl⟩ := hjA
      obtain ⟨b, _, hab⟩ := hjB
      have : (a : Fin r) = b := hab.symm
      exact b.2 (this ▸ a.2)
    change
      (z.1.1.map (Function.Embedding.subtype fun j => j ∈ V) ∪
        z.2.1.map (Function.Embedding.subtype fun j => j ∉ V)).card = k
    rw [Finset.card_union_of_disjoint hdisjoint,
      Finset.card_map, Finset.card_map, z.1.2, z.2.2]
    omega
  let splitEquiv (s : Fin (k + 1)) :
      {S : P // g S = s} ≃ PA s × PB s := {
    toFun S :=
      (⟨S.1.1.subtype (fun j => j ∈ V), by
          rw [hsubVCard S.1]
          exact congrArg Fin.val S.2⟩,
        ⟨S.1.1.subtype (fun j => j ∉ V), by
          rw [hsubNVCard S.1]
          exact congrArg (fun z : Fin (k + 1) => k - z.1) S.2⟩)
    invFun z := ⟨⟨merge s z, merge_card s z⟩, by
      apply Fin.ext
      change ((merge s z ∩ V).card) = s.1
      have hinter :
          merge s z ∩ V =
            z.1.1.map (Function.Embedding.subtype fun j => j ∈ V) := by
        ext j
        by_cases hjV : j ∈ V <;> simp [merge, hjV]
      rw [hinter, Finset.card_map, z.1.2]⟩
    left_inv S := by
      apply Subtype.ext
      apply Subtype.ext
      ext j
      by_cases hjV : j ∈ V <;> simp [merge, Finset.subtype, hjV]
    right_inv z := by
      apply Prod.ext
      · apply Subtype.ext
        ext j
        rw [Finset.mem_subtype]
        change
          (j.1 ∈
              z.1.1.map (Function.Embedding.subtype fun a => a ∈ V) ∪
                z.2.1.map (Function.Embedding.subtype fun a => a ∉ V)) ↔
            j ∈ z.1.1
        simp only [Finset.mem_union, Finset.mem_map]
        constructor
        · rintro (⟨a, ha, haj⟩ | ⟨b, hb, hbj⟩)
          · have haj' : a = j := Subtype.ext haj
            simpa [haj'] using ha
          · have hbjval : (b : Fin r) = j.1 := hbj
            have hbV : (b : Fin r) ∈ V := by
              rw [hbjval]
              exact j.2
            exact (b.2 hbV).elim
        · intro hj
          exact Or.inl ⟨j, hj, rfl⟩
      · apply Subtype.ext
        ext j
        rw [Finset.mem_subtype]
        change
          (j.1 ∈
              z.1.1.map (Function.Embedding.subtype fun a => a ∈ V) ∪
                z.2.1.map (Function.Embedding.subtype fun a => a ∉ V)) ↔
            j ∈ z.2.1
        simp only [Finset.mem_union, Finset.mem_map]
        constructor
        · rintro (⟨a, ha, haj⟩ | ⟨b, hb, hbj⟩)
          · exact (j.2 (haj.symm ▸ a.2)).elim
          · have hbj' : b = j := Subtype.ext hbj
            simpa [hbj'] using hb
        · intro hj
          exact Or.inr ⟨j, hj, rfl⟩
  }
  have hfiberCount (s : Fin (k + 1)) :
      Fintype.card {S : P // g S = s} =
        V.card.choose s.1 * (r - V.card).choose (k - s.1) := by
    rw [Fintype.card_congr (splitEquiv s), Fintype.card_prod]
    have hSVcard : Fintype.card SV = V.card := by
      simp [SV]
    have hSNVcard : Fintype.card SNV = r - V.card := by
      rw [Fintype.card_subtype_compl]
      simp [SV, SNV, hSVcard]
    rw [show Fintype.card (PA s) =
          V.card.choose s.1 by
        simp [PA, Fintype.card_finset_len, hSVcard]]
    rw [show Fintype.card (PB s) =
          (r - V.card).choose (k - s.1) by
        simp [PB, Fintype.card_finset_len, hSNVcard]]
  let corrTerm (s : Nat) : Int :=
    (-1 : Int) ^ (V.card + s) *
      ((Fintype.card F : Int) - 1) ^
        (r + 1 + s - V.card - k)
  have hregroup :
      (∑ S : P, corrTerm (S.1 ∩ V).card) =
        ∑ s : Fin (k + 1),
          (V.card.choose s.1 *
              (r - V.card).choose (k - s.1) : Nat) *
            corrTerm s.1 := by
    calc
      (∑ S : P, corrTerm (S.1 ∩ V).card) =
          ∑ S : P, corrTerm (g S).1 := by
        apply Finset.sum_congr rfl
        intro S _
        rfl
      _ = ∑ s : Fin (k + 1),
            ∑ _S : {S : P // g S = s}, corrTerm s.1 :=
        (Fintype.sum_fiberwise' g (fun s => corrTerm s.1)).symm
      _ = ∑ s : Fin (k + 1),
            (Fintype.card {S : P // g S = s} : Int) *
              corrTerm s.1 := by
        apply Finset.sum_congr rfl
        intro s _
        simp
      _ = ∑ s : Fin (k + 1),
            (V.card.choose s.1 *
                (r - V.card).choose (k - s.1) : Nat) *
              corrTerm s.1 := by
        apply Finset.sum_congr rfl
        intro s _
        rw [hfiberCount]
  have hcorrection :
      (∑ S : P,
          (-1 : Int) ^ (V.card + (S.1 ∩ V).card) *
            ((Fintype.card F : Int) - 1) ^
              (r + 1 + (S.1 ∩ V).card - V.card - k)) =
        HyperplaneCorrection (Fintype.card F) r k V.card := by
    change (∑ S : P, corrTerm (S.1 ∩ V).card) = _
    rw [hregroup]
    rw [Fin.sum_univ_eq_sum_range
      (fun s =>
        (V.card.choose s *
            (r - V.card).choose (k - s) : Nat) * corrTerm s)
      (k + 1)]
    unfold HyperplaneCorrection
    apply Finset.sum_congr rfl
    intro s hs
    have hslt : s < k + 1 := Finset.mem_range.mp hs
    have hsle : s ≤ k := by omega
    by_cases hg : V.card + k ≤ r + 1 + s
    · simp only [hVle, hg, and_self, if_true]
      simp only [corrTerm, Nat.cast_mul]
      ring
    · have hlt : r - V.card < k - s := by omega
      rw [Nat.choose_eq_zero_of_lt hlt]
      simp [hVle, hg]
  calc
    (Fintype.card F : Int) *
          (Set.ncard {x : Fin r → F |
            CoWeight x = k ∧ ∑ j, v j * x j = 0} : Int) =
        ∑ S : P,
          (((Fintype.card F : Int) - 1) ^ (r - k) +
            (-1 : Int) ^ (V.card + (S.1 ∩ V).card) *
              ((Fintype.card F : Int) - 1) ^
                (r + 1 + (S.1 ∩ V).card - V.card - k)) :=
      hsumFiber
    _ = (Fintype.card P : Int) *
          ((Fintype.card F : Int) - 1) ^ (r - k) +
        ∑ S : P,
          (-1 : Int) ^ (V.card + (S.1 ∩ V).card) *
            ((Fintype.card F : Int) - 1) ^
              (r + 1 + (S.1 ∩ V).card - V.card - k) := by
      rw [Finset.sum_add_distrib]
      simp
    _ = (CoWeightLayerSize (Fintype.card F) r k : Int) +
        HyperplaneCorrection (Fintype.card F) r k V.card := by
      rw [hbase, hcorrection]
    _ = (CoWeightLayerSize (Fintype.card F) r k : Int) +
        HyperplaneCorrection (Fintype.card F) r k
          (Set.ncard {j : Fin r | v j ≠ 0}) := by
      rw [hVcard]
