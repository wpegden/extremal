import Tablet.CoWeight
import Tablet.CoWeightLayerEstimates
import Tablet.CoWeightLayerSize
import Tablet.HyperplaneCoWeightLowerBound
import Tablet.RowHyperplaneEncoding

-- [TABLET NODE: NoncoordinateHyperplaneDeficit]
theorem NoncoordinateHyperplaneDeficit
    (F : Type) [Field F] [Fintype F] (C : VectorFamily F) (r k : Nat)
    (hq : Fintype.card F ≠ 2) (hk : 1 ≤ k)
    (hlarge : 3 * (Fintype.card F) ^ 2 * k ≤ r)
    (E : RowHyperplaneEncoding C r k)
    (hnoncoordinate :
      ∃ i : Fin C.rowCount,
        2 ≤ Set.ncard {j : Fin r | E.normal i j ≠ 0}) :
    C.columns.card <
      CoWeightLayerSize (Fintype.card F) r k := by
-- BODY
  classical
  let q := Fintype.card F
  let t := Set.ncard {i : Fin C.rowCount | E.normal i = 0}
  let κ := k - t
  let project : (Fin C.rowCount → F) → (Fin r → F) :=
    fun x j => x (E.selected j)
  let A : Set (Fin r → F) := project '' (C.columns : Set (Fin C.rowCount → F))
  have hq2 : 2 ≤ q := by
    dsimp only [q]
    exact Fintype.one_lt_card
  have hq3 : 3 ≤ q := by omega
  have ht : t ≤ k := E.trivial_le
  have hκk : κ ≤ k := by simp only [κ]; omega
  have hkr : k ≤ r := by
    have hc : 1 ≤ 3 * q ^ 2 := by nlinarith
    calc
      k = 1 * k := by simp
      _ ≤ (3 * q ^ 2) * k := Nat.mul_le_mul_right k hc
      _ = 3 * q ^ 2 * k := by ring
      _ ≤ r := hlarge
  have hκr : κ ≤ r := hκk.trans hkr
  have hlargeκ : 2 * (q - 1) * κ ≤ r := by
    have hq_sq : q ≤ q ^ 2 := by nlinarith
    have hc : 2 * (q - 1) ≤ 3 * q ^ 2 := by
      calc
        2 * (q - 1) ≤ 2 * q :=
          Nat.mul_le_mul_left 2 (Nat.sub_le q 1)
        _ ≤ 3 * q := by omega
        _ ≤ 3 * q ^ 2 := Nat.mul_le_mul_left 3 hq_sq
    calc
      2 * (q - 1) * κ ≤ 3 * q ^ 2 * κ :=
        Nat.mul_le_mul_right κ hc
      _ ≤ 3 * q ^ 2 * k := Nat.mul_le_mul_left _ hκk
      _ ≤ r := hlarge
  have hproject_inj :
      Set.InjOn project (C.columns : Set (Fin C.rowCount → F)) := by
    intro x hx y hy hxy
    have hsub :
        (⟨x, hx⟩ : C.columns) = (⟨y, hy⟩ : C.columns) :=
      E.projection_injective hxy
    exact congrArg Subtype.val hsub
  have hAcard : A.ncard = C.columns.card := by
    calc
      A.ncard =
          (C.columns : Set (Fin C.rowCount → F)).ncard := by
            exact hproject_inj.ncard_image
      _ = C.columns.card := by simp
  have hmemA (y : Fin r → F) :
      y ∈ A ↔ ∃ x ∈ C.columns, project x = y := by
    simp only [A, Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x, hx, hxy⟩
  obtain ⟨i, hi⟩ := hnoncoordinate
  let v : Fin r → F := E.normal i
  have hv : 2 ≤ Set.ncard {j : Fin r | v j ≠ 0} := hi
  have hselected_ne (a : Fin r) : i ≠ E.selected a := by
    intro heq
    subst i
    have hsupp :
        {j : Fin r | E.normal (E.selected a) j ≠ 0} = {a} := by
      ext j
      simp [E.selected_normal]
    rw [hsupp] at hi
    simp at hi
  have hcolumn_nontrivial_count
      (x : Fin C.rowCount → F) (hx : x ∈ C.columns) :
      (Finset.univ.filter fun a : Fin C.rowCount =>
        E.normal a ≠ 0 ∧
          ∑ j, E.normal a j * x (E.selected j) = 0).card = κ := by
    have hz := E.zero_count x hx
    have hNcard :
        (Finset.univ.filter fun a : Fin C.rowCount =>
          E.normal a ≠ 0 ∧
            ∑ j, E.normal a j * x (E.selected j) = 0).card =
          Set.ncard {a : Fin C.rowCount |
            E.normal a ≠ 0 ∧
              ∑ j, E.normal a j * x (E.selected j) = 0} := by
      rw [Set.ncard_eq_toFinset_card]
      congr 1
      ext a
      simp
    have hz' :
        t + (Finset.univ.filter fun a : Fin C.rowCount =>
          E.normal a ≠ 0 ∧
            ∑ j, E.normal a j * x (E.selected j) = 0).card = k := by
      rw [hNcard]
      simpa only [t] using hz
    simp only [κ]
    omega
  have hcoWeight_le
      (x : Fin C.rowCount → F) (hx : x ∈ C.columns) :
      CoWeight (project x) ≤ κ := by
    let Z := Finset.univ.filter fun j : Fin r => project x j = 0
    let N := Finset.univ.filter fun a : Fin C.rowCount =>
      E.normal a ≠ 0 ∧
        ∑ j, E.normal a j * x (E.selected j) = 0
    have hmap : Finset.image E.selected Z ⊆ N := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
      have hjzero : project x j = 0 := (Finset.mem_filter.mp hj).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro hnormal
        have hvalue := congrFun hnormal j
        rw [E.selected_normal] at hvalue
        simp at hvalue
      · simp_rw [E.selected_normal]
        simpa [project] using hjzero
    have hZle : Z.card ≤ N.card := by
      rw [← Finset.card_image_of_injective Z E.selected_injective]
      exact Finset.card_le_card hmap
    have hN : N.card = κ := hcolumn_nontrivial_count x hx
    simpa only [CoWeight, project, Z, N, hN] using hZle
  have hexclude
      (x : Fin C.rowCount → F) (hx : x ∈ C.columns)
      (hweight : CoWeight (project x) = κ) :
      ∑ j, v j * project x j ≠ 0 := by
    intro hdot
    let Z := Finset.univ.filter fun j : Fin r => project x j = 0
    let N := Finset.univ.filter fun a : Fin C.rowCount =>
      E.normal a ≠ 0 ∧
        ∑ j, E.normal a j * x (E.selected j) = 0
    have hmap : Finset.image E.selected Z ⊆ N := by
      intro a ha
      rcases Finset.mem_image.mp ha with ⟨j, hj, rfl⟩
      have hjzero : project x j = 0 := (Finset.mem_filter.mp hj).2
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro hnormal
        have hvalue := congrFun hnormal j
        rw [E.selected_normal] at hvalue
        simp at hvalue
      · simp_rw [E.selected_normal]
        simpa [project] using hjzero
    have hiN : i ∈ N := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro hivzero
        have : {j : Fin r | v j ≠ 0} = ∅ := by
          ext j
          simp [v, hivzero]
        rw [this] at hv
        simp at hv
      · simpa [v, project] using hdot
    have hinot : i ∉ Finset.image E.selected Z := by
      intro himem
      rcases Finset.mem_image.mp himem with ⟨j, -, hji⟩
      exact hselected_ne j hji.symm
    have hinsert : insert i (Finset.image E.selected Z) ⊆ N := by
      intro a ha
      simp only [Finset.mem_insert] at ha
      rcases ha with rfl | ha
      · exact hiN
      · exact hmap ha
    have hZN : Z.card + 1 ≤ N.card := by
      calc
        Z.card + 1 = (insert i (Finset.image E.selected Z)).card := by
          rw [Finset.card_insert_of_notMem hinot,
            Finset.card_image_of_injective Z E.selected_injective]
        _ ≤ N.card := Finset.card_le_card hinsert
    have hZ : Z.card = κ := by
      simpa only [CoWeight, project, Z] using hweight
    have hN : N.card = κ := hcolumn_nontrivial_count x hx
    omega
  let layer : Set (Fin r → F) := {x | CoWeight x = κ}
  let slice : Set (Fin r → F) :=
    {x | CoWeight x = κ ∧ ∑ j, v j * x j = 0}
  let tail : Set (Fin r → F) := {x | CoWeight x < κ}
  have hA_subset : A ⊆ (layer \ slice) ∪ tail := by
    intro y hy
    rw [hmemA] at hy
    rcases hy with ⟨x, hx, rfl⟩
    have hle := hcoWeight_le x hx
    by_cases heq : CoWeight (project x) = κ
    · left
      refine ⟨heq, ?_⟩
      intro hslice
      exact hexclude x hx heq hslice.2
    · right
      exact Nat.lt_of_le_of_ne hle heq
  have hslice_layer : slice ⊆ layer := by
    intro x hx
    exact hx.1
  have exactCoWeightCount (n j : Nat) :
      Set.ncard {x : Fin n → F | CoWeight x = j} =
        CoWeightLayerSize q n j := by
    by_cases hjn : j ≤ n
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
          CoWeight x = j ↔ (e₀ x).1.card = n - j := by
        have := hsum x
        omega
      let e :
          {x : Fin n → F // CoWeight x = j} ≃
            Σ s : {s : Finset (Fin n) // s.card = n - j},
              ∀ _i : s.1, {a : F // a ≠ 0} :=
        (e₀.subtypeEquiv hprop).trans
          (Equiv.subtypeSigmaEquiv
            (fun s : Finset (Fin n) => ∀ _i : s, {a : F // a ≠ 0})
            (fun s => s.card = n - j))
      calc
        Set.ncard {x : Fin n → F | CoWeight x = j} =
            Nat.card {x : Fin n → F // CoWeight x = j} := by
              exact (Nat.card_coe_set_eq
                {x : Fin n → F | CoWeight x = j}).symm
        _ = Fintype.card {x : Fin n → F // CoWeight x = j} :=
          Nat.card_eq_fintype_card
        _ = Fintype.card
            (Σ s : {s : Finset (Fin n) // s.card = n - j},
              ∀ _i : s.1, {a : F // a ≠ 0}) :=
          Fintype.card_congr e
        _ = n.choose (n - j) * (Fintype.card F - 1) ^ (n - j) := by
          have hcard
              (s : {s : Finset (Fin n) // s.card = n - j}) :
              Fintype.card (∀ _i : s.1, {a : F // a ≠ 0}) =
                (Fintype.card F - 1) ^ (n - j) := by
            rw [Fintype.card_pi]
            simp [Fintype.card_subtype_compl, s.prop]
          rw [Fintype.card_sigma]
          simp_rw [hcard]
          simp [Fintype.card_finset_len]
        _ = n.choose j * (Fintype.card F - 1) ^ (n - j) := by
          rw [Nat.choose_symm hjn]
        _ = CoWeightLayerSize q n j := by
          simp only [CoWeightLayerSize, q]
    · have hnj : n < j := Nat.lt_of_not_ge hjn
      have hempty : {x : Fin n → F | CoWeight x = j} = ∅ := by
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
      rw [hempty, Set.ncard_empty]
      simp [CoWeightLayerSize, Nat.choose_eq_zero_of_lt hnj]
  have hlayer_card :
      layer.ncard = CoWeightLayerSize q r κ := by
    simpa only [layer] using exactCoWeightCount r κ
  have htail_card :
      tail.ncard =
        ∑ j ∈ Finset.range κ, CoWeightLayerSize q r j := by
    let T := Finset.univ.filter fun x : Fin r → F => CoWeight x < κ
    have hmaps :
        Set.MapsTo CoWeight (T : Set (Fin r → F))
          (Finset.range κ : Set Nat) := by
      intro x hx
      simpa only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_range] using hx
    have hfiber (j : Nat) (hj : j ∈ Finset.range κ) :
        (T.filter fun x => CoWeight x = j).card =
          CoWeightLayerSize q r j := by
      rw [← Set.ncard_coe_finset]
      have hset :
          (T.filter fun x => CoWeight x = j : Finset (Fin r → F)) =
            Finset.univ.filter fun x => CoWeight x = j := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, T]
        constructor
        · exact fun hx => hx.2
        · intro hx
          exact ⟨by
            rw [hx]
            exact Finset.mem_range.mp hj, hx⟩
      rw [hset]
      simpa using exactCoWeightCount r j
    calc
      tail.ncard = T.card := by
        rw [← Set.ncard_coe_finset]
        congr 1
        ext x
        simp [tail, T]
      _ = ∑ j ∈ Finset.range κ,
            (T.filter fun x => CoWeight x = j).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
      _ = ∑ j ∈ Finset.range κ, CoWeightLayerSize q r j := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hfiber j hj
  have hdisjoint : Disjoint (layer \ slice) tail := by
    rw [Set.disjoint_left]
    intro x hx hxtail
    have hxweight : CoWeight x = κ := hx.1
    exact (Nat.ne_of_lt hxtail) hxweight
  have hunion_card :
      ((layer \ slice) ∪ tail).ncard =
        (CoWeightLayerSize q r κ - slice.ncard) + tail.ncard := by
    rw [Set.ncard_union_eq hdisjoint,
      Set.ncard_diff hslice_layer (Set.toFinite _), hlayer_card]
  have hscaled_slice :
      (q - 2) * CoWeightLayerSize q r κ ≤
        q * (q - 1) * slice.ncard := by
    simpa only [q, v, slice] using
      HyperplaneCoWeightLowerBound F r κ hκr (E.normal i) hi hlargeκ
  have htail_lt_slice : tail.ncard < slice.ncard := by
    by_cases hκzero : κ = 0
    · have htailzero : tail.ncard = 0 := by
        rw [htail_card, hκzero]
        simp
      have hlayer_pos : 0 < CoWeightLayerSize q r 0 := by
        simp [CoWeightLayerSize]
        exact pow_pos (by omega) _
      have hrhs_pos :
          0 < (q - 2) * CoWeightLayerSize q r 0 :=
        Nat.mul_pos (by omega) hlayer_pos
      have hslice_pos : 0 < slice.ncard := by
        by_contra hnot
        have hz : slice.ncard = 0 := Nat.eq_zero_of_not_pos hnot
        have hs := hscaled_slice
        rw [hκzero, hz] at hs
        simp only [mul_zero] at hs
        exact (Nat.not_lt_of_ge hs) hrhs_pos
      omega
    · have hκpos : 1 ≤ κ := by omega
      have hest :=
        CoWeightLayerEstimates q r k hq3 hk hlarge
      have hprefix :
          tail.ncard ≤ 2 * CoWeightLayerSize q r (κ - 1) := by
        rw [htail_card]
        have hp := hest.2.2.2.1 κ hκk
        simpa [hκzero] using hp
      have hstrict :=
        hest.2.2.2.2 κ hκpos hκk
      have hmul :
          q * (q - 1) * tail.ncard <
            q * (q - 1) * slice.ncard := by
        calc
          q * (q - 1) * tail.ncard ≤
              q * (q - 1) *
                (2 * CoWeightLayerSize q r (κ - 1)) :=
            Nat.mul_le_mul_left _ hprefix
          _ < (q - 2) * CoWeightLayerSize q r κ := hstrict
          _ ≤ q * (q - 1) * slice.ncard := hscaled_slice
      exact Nat.lt_of_mul_lt_mul_left hmul
  have hA_lt_layer : A.ncard < CoWeightLayerSize q r κ := by
    have hsubset_card :
        A.ncard ≤ ((layer \ slice) ∪ tail).ncard :=
      Set.ncard_le_ncard hA_subset (Set.toFinite _)
    have hslice_le :
        slice.ncard ≤ CoWeightLayerSize q r κ := by
      rw [← hlayer_card]
      exact Set.ncard_le_ncard hslice_layer (Set.toFinite _)
    rw [hunion_card] at hsubset_card
    omega
  have hlayer_mono :
      CoWeightLayerSize q r κ ≤ CoWeightLayerSize q r k :=
    (CoWeightLayerEstimates q r k hq3 hk hlarge).2.2.1 κ hκk
  rw [← hAcard]
  exact hA_lt_layer.trans_le hlayer_mono
