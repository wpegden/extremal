import Tablet.CoWeight
import Tablet.CoWeightLayerEstimates
import Tablet.CoWeightLayerSize
import Tablet.ExactCoWeightCount
import Tablet.RowHyperplaneEncoding
import Tablet.WeightedZeroSetLYM

-- [TABLET NODE: CoordinateHyperplaneBound]
theorem CoordinateHyperplaneBound
    (F : Type) [Field F] [Fintype F] (C : VectorFamily F) (r k : Nat)
    (hq : Fintype.card F ≠ 2) (hk : 1 ≤ k)
    (hlarge : 3 * (Fintype.card F) ^ 2 * k ≤ r)
    (E : RowHyperplaneEncoding C r k)
    (hcoordinate : ∀ i : Fin C.rowCount,
      E.normal i = 0 ∨
        Set.ncard {j : Fin r | E.normal i j ≠ 0} = 1) :
    C.columns.card ≤
        CoWeightLayerSize (Fintype.card F) r k ∧
      (C.columns.card =
          CoWeightLayerSize (Fintype.card F) r k →
        C.rowCount = r ∧
          ∀ x : Fin C.rowCount → F,
            x ∈ C.columns ↔ CoWeight x = k) := by
-- BODY
  classical
  let q := Fintype.card F
  let t := Set.ncard {i : Fin C.rowCount | E.normal i = 0}
  let κ := k - t
  let project : (Fin C.rowCount → F) → (Fin r → F) :=
    fun x j => x (E.selected j)
  let B : Finset (Fin r → F) := C.columns.image project
  let support (i : Fin C.rowCount) : Finset (Fin r) :=
    Finset.univ.filter fun j => E.normal i j ≠ 0
  let Z (y : Fin r → F) : Finset (Fin r) :=
    Finset.univ.filter fun j => y j = 0
  let m (j : Fin r) : Nat :=
    (Finset.univ.filter fun i : Fin C.rowCount =>
      E.normal i j ≠ 0).card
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
  have hrpos : 0 < r := lt_of_lt_of_le (by omega) hkr
  have hsupport_card (i : Fin C.rowCount) (hi : E.normal i ≠ 0) :
      (support i).card = 1 := by
    have hi' := hcoordinate i
    rcases hi' with hzero | hone
    · exact (hi hzero).elim
    · calc
        (support i).card =
            Set.ncard {j : Fin r | E.normal i j ≠ 0} := by
              rw [← Set.ncard_coe_finset]
              congr 1
              ext j
              simp [support]
        _ = 1 := hone
  have hsupport_zero (i : Fin C.rowCount) (hi : E.normal i = 0) :
      support i = ∅ := by
    ext j
    simp [support, hi]
  have hdot_support (i : Fin C.rowCount) (y : Fin r → F)
      (hi : E.normal i ≠ 0) :
      (∑ j, E.normal i j * y j = 0) ↔
        ∃ j ∈ support i, y j = 0 := by
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hsupport_card i hi)
    have hcoeff : E.normal i a ≠ 0 := by
      have : a ∈ support i := by simp [ha]
      simpa [support] using this
    have hsum :
        (∑ j, E.normal i j * y j) =
          ∑ j ∈ support i, E.normal i j * y j := by
      symm
      apply Finset.sum_subset (Finset.filter_subset (s := Finset.univ) _)
      intro j _ hj
      have hz : E.normal i j = 0 := by
        simpa [support] using hj
      simp [hz]
    rw [hsum, ha]
    simp [hcoeff]
  have hrow_fiber (i : Fin C.rowCount) (y : Fin r → F) :
      ((support i).filter fun j => y j = 0).card =
        if E.normal i ≠ 0 ∧ (∑ j, E.normal i j * y j = 0)
        then 1 else 0 := by
    by_cases hi : E.normal i = 0
    · simp [hi, hsupport_zero i hi]
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hsupport_card i hi)
      have hd := hdot_support i y hi
      rw [ha] at hd
      simp only [Finset.mem_singleton] at hd
      by_cases hy : y a = 0
      · have hdot := hd.mpr ⟨a, rfl, hy⟩
        have hfilter :
            (({a} : Finset (Fin r)).filter fun j => y j = 0) =
              ({a} : Finset (Fin r)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · exact fun h => h.1
          · intro h
            subst j
            exact ⟨rfl, hy⟩
        rw [ha, hfilter]
        simp [hi, hdot]
      · have hdot : ∑ j, E.normal i j * y j ≠ 0 := by
          intro h
          obtain ⟨j, rfl, hz⟩ := hd.mp h
          exact hy hz
        have hfilter :
            (({a} : Finset (Fin r)).filter fun j => y j = 0) =
              (∅ : Finset (Fin r)) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_singleton,
            Finset.notMem_empty, iff_false]
          rintro ⟨rfl, h⟩
          exact hy h
        rw [ha, hfilter]
        simp [hi, hdot]
  have hincidence (y : Fin r → F) :
      (Finset.univ.filter fun i : Fin C.rowCount =>
        E.normal i ≠ 0 ∧
          ∑ j, E.normal i j * y j = 0).card =
        ∑ j ∈ Z y, m j := by
    calc
      (Finset.univ.filter fun i : Fin C.rowCount =>
          E.normal i ≠ 0 ∧
            ∑ j, E.normal i j * y j = 0).card =
          ∑ i : Fin C.rowCount,
            if E.normal i ≠ 0 ∧
                ∑ j, E.normal i j * y j = 0 then (1 : Nat) else 0 := by
              exact (Finset.sum_boole
                (R := Nat)
                (fun i : Fin C.rowCount =>
                  E.normal i ≠ 0 ∧
                    ∑ j, E.normal i j * y j = 0)
                Finset.univ).symm
      _ = ∑ i : Fin C.rowCount,
            ((support i).filter fun j => y j = 0).card := by
          apply Finset.sum_congr rfl
          intro i _
          exact (hrow_fiber i y).symm
      _ = ∑ i : Fin C.rowCount, ∑ j : Fin r,
            if E.normal i j ≠ 0 ∧ y j = 0 then (1 : Nat) else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_boole]
          congr 1
          ext j
          simp [support, and_comm]
      _ = ∑ j : Fin r, ∑ i : Fin C.rowCount,
            if E.normal i j ≠ 0 ∧ y j = 0 then (1 : Nat) else 0 :=
          Finset.sum_comm
      _ = ∑ j : Fin r, if y j = 0 then m j else 0 := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hy : y j = 0
          · rw [if_pos hy, Finset.sum_boole]
            simp [m, hy]
          · rw [if_neg hy]
            simp [hy]
      _ = ∑ j ∈ Z y, m j := by
          change (∑ j : Fin r, if y j = 0 then m j else 0) =
            ∑ j ∈ Finset.univ.filter (fun j => y j = 0), m j
          rw [Finset.sum_filter]
  have hproject_inj :
      Set.InjOn project (C.columns : Set (Fin C.rowCount → F)) := by
    intro x hx y hy hxy
    have hsub :
        (⟨x, hx⟩ : C.columns) = (⟨y, hy⟩ : C.columns) :=
      E.projection_injective hxy
    exact congrArg Subtype.val hsub
  have hBcard : B.card = C.columns.card := by
    exact Finset.card_image_of_injOn hproject_inj
  have hmemB (y : Fin r → F) :
      y ∈ B ↔ ∃ x ∈ C.columns, project x = y := by
    simp only [B, Finset.mem_image]
  have hmpos (j : Fin r) : 0 < m j := by
    simp only [m, Finset.card_pos]
    refine ⟨E.selected j, ?_⟩
    simp [E.selected_normal]
  have hcolumn_nontrivial_count
      (x : Fin C.rowCount → F) (hx : x ∈ C.columns) :
      (Finset.univ.filter fun i : Fin C.rowCount =>
        E.normal i ≠ 0 ∧
          ∑ j, E.normal i j * project x j = 0).card = κ := by
    have hz := E.zero_count x hx
    have hNcard :
        (Finset.univ.filter fun i : Fin C.rowCount =>
          E.normal i ≠ 0 ∧
            ∑ j, E.normal i j * project x j = 0).card =
          Set.ncard {i : Fin C.rowCount |
            E.normal i ≠ 0 ∧
              ∑ j, E.normal i j * x (E.selected j) = 0} := by
      rw [Set.ncard_eq_toFinset_card]
      congr 1
      ext i
      simp [project]
    have hz' :
        t + (Finset.univ.filter fun i : Fin C.rowCount =>
          E.normal i ≠ 0 ∧
            ∑ j, E.normal i j * project x j = 0).card = k := by
      rw [hNcard]
      simpa only [t] using hz
    simp only [κ]
    omega
  have hweighted (y : Fin r → F) (hy : y ∈ B) :
      ∑ j ∈ Z y, m j = κ := by
    rw [hmemB] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [← hincidence]
    exact hcolumn_nontrivial_count x hx
  have hZcard (y : Fin r → F) :
      (Z y).card = CoWeight y := by
    simp only [Z, CoWeight]
  have hcoWeight_le (y : Fin r → F) (hy : y ∈ B) :
      CoWeight y ≤ κ := by
    rw [← hZcard]
    calc
      (Z y).card = ∑ j ∈ Z y, 1 := Finset.card_eq_sum_ones _
      _ ≤ ∑ j ∈ Z y, m j := by
        apply Finset.sum_le_sum
        intro j _
        exact hmpos j
      _ = κ := hweighted y hy
  have hanti : ∀ x ∈ B, ∀ y ∈ B,
      ({j : Fin r | x j = 0} : Set (Fin r)) ⊂
          {j : Fin r | y j = 0} →
        False := by
    intro x hx y hy hstrict
    obtain ⟨j, hjyset, hjxset⟩ := Set.not_subset.mp hstrict.2
    have hjy : j ∈ Z y := by simpa [Z] using hjyset
    have hjx : j ∉ Z x := by simpa [Z] using hjxset
    have hfin : Z x ⊂ Z y := by
      rw [Finset.ssubset_iff_subset_ne]
      constructor
      · intro j hj
        have hjset : j ∈ ({j : Fin r | x j = 0} : Set (Fin r)) := by
          simpa [Z] using hj
        have := hstrict.1 hjset
        simpa [Z] using this
      · intro heq
        exact hjx (heq ▸ hjy)
    have hsumlt :
        (∑ a ∈ Z x, m a) < ∑ a ∈ Z y, m a := by
      exact Finset.sum_lt_sum_of_subset hfin.1 hjy hjx
        (hmpos j) (fun a _ _ => Nat.zero_le _)
    rw [hweighted x hx, hweighted y hy] at hsumlt
    exact (Nat.lt_irrefl κ hsumlt)
  have hsupport_coweight (y : Fin r → F) :
      (Function.support y).ncard + CoWeight y = r := by
    have hsupp :
        (Function.support y).ncard =
          (Finset.univ.filter fun j : Fin r => y j ≠ 0).card := by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext j
      simp [Function.mem_support]
    have hpart :=
      Finset.card_filter_add_card_filter_not
        (s := Finset.univ) (fun j : Fin r => y j = 0)
    rw [hsupp]
    unfold CoWeight
    simpa [add_comm] using hpart
  let L := CoWeightLayerSize q r κ
  have hLpos : 0 < L := by
    have hκr : κ ≤ r := hκk.trans hkr
    unfold L CoWeightLayerSize
    exact Nat.mul_pos (Nat.choose_pos hκr) (pow_pos (by omega) _)
  have hest := CoWeightLayerEstimates q r k hq3 hk hlarge
  have hlayer_mono {a b : Nat} (hab : a ≤ b) (hbk : b ≤ k) :
      CoWeightLayerSize q r a ≤ CoWeightLayerSize q r b := by
    exact Nat.le_induction (m := a)
      (P := fun n _ =>
        n ≤ k →
          CoWeightLayerSize q r a ≤ CoWeightLayerSize q r n)
      (fun _ => Nat.le_refl _)
      (fun n han ih hnk =>
        (ih (by omega)).trans
          (Nat.le_of_lt (hest.2.1 n (by omega))))
      b hab hbk
  have hdenominator
      (i : Nat) (hi : i ≤ r) (y : Fin r → F)
      (hyi : (Function.support y).ncard = i) :
      r.choose i * (q - 1) ^ i =
        CoWeightLayerSize q r (CoWeight y) := by
    have hsum := hsupport_coweight y
    have hweight_r : CoWeight y ≤ r := by omega
    have hri : r - CoWeight y = i := by omega
    unfold CoWeightLayerSize
    calc
      r.choose i * (q - 1) ^ i =
          r.choose (r - CoWeight y) *
            (q - 1) ^ (r - CoWeight y) := by rw [hri]
      _ = r.choose (CoWeight y) *
            (q - 1) ^ (r - CoWeight y) := by
              rw [Nat.choose_symm hweight_r]
  have hterm (i : Nat) (hi : i ∈ Finset.range (r + 1)) :
      ((B.filter fun y => (Function.support y).ncard = i).card : Rat) /
          (L : Rat) ≤
        ((B.filter fun y => (Function.support y).ncard = i).card : Rat) /
          ((r.choose i * (q - 1) ^ i : Nat) : Rat) := by
    by_cases hempty :
        (B.filter fun y => (Function.support y).ncard = i).card = 0
    · simp [hempty]
    · obtain ⟨y, hy⟩ :=
        Finset.card_pos.mp (Nat.pos_of_ne_zero hempty)
      have hyB : y ∈ B := (Finset.mem_filter.mp hy).1
      have hyi : (Function.support y).ncard = i :=
        (Finset.mem_filter.mp hy).2
      have hi_r : i ≤ r :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hweightκ : CoWeight y ≤ κ := hcoWeight_le y hyB
      have hden :
          r.choose i * (q - 1) ^ i ≤ L := by
        rw [hdenominator i hi_r y hyi]
        exact hlayer_mono hweightκ hκk
      have hdenpos :
          0 < r.choose i * (q - 1) ^ i :=
        Nat.mul_pos (Nat.choose_pos hi_r) (pow_pos (by omega) _)
      exact div_le_div_of_nonneg_left
        (by positivity)
        (by exact_mod_cast hdenpos)
        (by exact_mod_cast hden)
  have hcardfib :
      B.card =
        ∑ i ∈ Finset.range (r + 1),
          (B.filter fun y => (Function.support y).ncard = i).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro y hy
    have hs := hsupport_coweight y
    simp only [Finset.mem_coe, Finset.mem_range]
    omega
  have hbase :
      (B.card : Rat) / (L : Rat) ≤
        ∑ i ∈ Finset.range (r + 1),
          ((B.filter fun y => (Function.support y).ncard = i).card : Rat) /
            ((r.choose i * (q - 1) ^ i : Nat) : Rat) := by
    calc
      (B.card : Rat) / (L : Rat) =
          (∑ i ∈ Finset.range (r + 1),
            ((B.filter fun y =>
              (Function.support y).ncard = i).card : Rat)) / (L : Rat) := by
                congr 1
                exact_mod_cast hcardfib
      _ = ∑ i ∈ Finset.range (r + 1),
            ((B.filter fun y =>
              (Function.support y).ncard = i).card : Rat) / (L : Rat) := by
                simp only [div_eq_mul_inv, Finset.sum_mul]
      _ ≤ ∑ i ∈ Finset.range (r + 1),
            ((B.filter fun y =>
              (Function.support y).ncard = i).card : Rat) /
              ((r.choose i * (q - 1) ^ i : Nat) : Rat) := by
                exact Finset.sum_le_sum fun i hi => hterm i hi
  have hlym :
      (∑ i ∈ Finset.range (r + 1),
          ((B.filter fun y => (Function.support y).ncard = i).card : Rat) /
            ((r.choose i * (q - 1) ^ i : Nat) : Rat)) ≤ 1 := by
    simpa only [q] using WeightedZeroSetLYM F r B hanti
  have hB_le_L : B.card ≤ L := by
    have hrat := hbase.trans hlym
    have hLposQ : (0 : Rat) < (L : Rat) := by exact_mod_cast hLpos
    have hcast : (B.card : Rat) ≤ (L : Rat) := by
      have := (div_le_iff₀ hLposQ).mp hrat
      simpa using this
    exact_mod_cast hcast
  have hL_le_k :
      L ≤ CoWeightLayerSize q r k :=
    hest.2.2.1 κ hκk
  have hbound :
      C.columns.card ≤ CoWeightLayerSize q r k := by
    rw [← hBcard]
    exact hB_le_L.trans hL_le_k
  refine ⟨by simpa only [q] using hbound, ?_⟩
  intro heq
  have hB_eq_k :
      B.card = CoWeightLayerSize q r k := by
    rw [hBcard]
    simpa only [q] using heq
  have hB_eq_L : B.card = L := by omega
  have hL_eq_k :
      L = CoWeightLayerSize q r k := by omega
  have hκeq : κ = k := by
    by_contra hne
    have hκlt : κ < k := Nat.lt_of_le_of_ne hκk hne
    have hstrict :
        L < CoWeightLayerSize q r k := by
      calc
        L = CoWeightLayerSize q r κ := rfl
        _ < CoWeightLayerSize q r (κ + 1) :=
          hest.2.1 κ hκlt
        _ ≤ CoWeightLayerSize q r k :=
          hlayer_mono (by omega) (Nat.le_refl k)
    omega
  have htzero : t = 0 := by
    simp only [κ] at hκeq
    omega
  have hallweight (y : Fin r → F) (hy : y ∈ B) :
      CoWeight y = k := by
    have hle : CoWeight y ≤ k := by
      rw [← hκeq]
      exact hcoWeight_le y hy
    by_contra hne
    have hlt : CoWeight y < k := by omega
    let i := (Function.support y).ncard
    have hi_r : i ≤ r := by
      have hs := hsupport_coweight y
      simp only [i]
      omega
    have hi : i ∈ Finset.range (r + 1) := by
      simp only [Finset.mem_range]
      omega
    have hyfiber :
        y ∈ B.filter fun z => (Function.support z).ncard = i := by
      simp [i, hy]
    have hfiberpos :
        0 < (B.filter fun z =>
          (Function.support z).ncard = i).card :=
      Finset.card_pos.mpr ⟨y, hyfiber⟩
    have hdeneq :
        r.choose i * (q - 1) ^ i =
          CoWeightLayerSize q r (CoWeight y) :=
      hdenominator i hi_r y rfl
    have hdenpos :
        0 < r.choose i * (q - 1) ^ i :=
      Nat.mul_pos (Nat.choose_pos hi_r) (pow_pos (by omega) _)
    have hlayerlt :
        CoWeightLayerSize q r (CoWeight y) < L := by
      calc
        CoWeightLayerSize q r (CoWeight y) <
            CoWeightLayerSize q r (CoWeight y + 1) :=
          hest.2.1 (CoWeight y) (by omega)
        _ ≤ CoWeightLayerSize q r κ :=
          hlayer_mono (by omega) hκk
        _ = L := rfl
    have hstrictterm :
        ((B.filter fun z =>
          (Function.support z).ncard = i).card : Rat) / (L : Rat) <
          ((B.filter fun z =>
            (Function.support z).ncard = i).card : Rat) /
            ((r.choose i * (q - 1) ^ i : Nat) : Rat) := by
      apply div_lt_div_of_pos_left
      · exact_mod_cast hfiberpos
      · exact_mod_cast hdenpos
      · rw [hdeneq]
        exact_mod_cast hlayerlt
    have hsumstrict :
        (∑ a ∈ Finset.range (r + 1),
            ((B.filter fun z =>
              (Function.support z).ncard = a).card : Rat) / (L : Rat)) <
          ∑ a ∈ Finset.range (r + 1),
            ((B.filter fun z =>
              (Function.support z).ncard = a).card : Rat) /
                ((r.choose a * (q - 1) ^ a : Nat) : Rat) := by
      apply Finset.sum_lt_sum
      · intro a ha
        exact hterm a ha
      · exact ⟨i, hi, hstrictterm⟩
    have hbaseeq :
        (B.card : Rat) / (L : Rat) =
          ∑ a ∈ Finset.range (r + 1),
            ((B.filter fun z =>
              (Function.support z).ncard = a).card : Rat) / (L : Rat) := by
      calc
        (B.card : Rat) / (L : Rat) =
            (∑ a ∈ Finset.range (r + 1),
              ((B.filter fun z =>
                (Function.support z).ncard = a).card : Rat)) / (L : Rat) := by
                  congr 1
                  exact_mod_cast hcardfib
        _ = ∑ a ∈ Finset.range (r + 1),
              ((B.filter fun z =>
                (Function.support z).ncard = a).card : Rat) / (L : Rat) := by
                  simp only [div_eq_mul_inv, Finset.sum_mul]
    have htoo_large :
        (1 : Rat) <
          ∑ a ∈ Finset.range (r + 1),
            ((B.filter fun z =>
              (Function.support z).ncard = a).card : Rat) /
                ((r.choose a * (q - 1) ^ a : Nat) : Rat) := by
      have hLneQ : (L : Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hLpos)
      calc
        (1 : Rat) = (B.card : Rat) / (L : Rat) := by
          rw [hB_eq_L]
          exact (div_self hLneQ).symm
        _ = ∑ a ∈ Finset.range (r + 1),
              ((B.filter fun z =>
                (Function.support z).ncard = a).card : Rat) / (L : Rat) :=
          hbaseeq
        _ < _ := hsumstrict
    exact (not_lt_of_ge hlym) htoo_large
  let layer : Set (Fin r → F) := {y | CoWeight y = k}
  have hBsubset : (B : Set (Fin r → F)) ⊆ layer := by
    intro y hy
    exact hallweight y hy
  have hlayer_card :
      layer.ncard = CoWeightLayerSize q r k := by
    simpa only [layer, CoWeightLayerSize, q] using
      ExactCoWeightCount F r k
  have hB_layer : (B : Set (Fin r → F)) = layer := by
    apply Set.eq_of_subset_of_ncard_le hBsubset
    · rw [hlayer_card, Set.ncard_coe_finset, hB_eq_k]
  have hmone (j : Fin r) : m j = 1 := by
    have hkpred : k - 1 ≤ (Finset.univ.erase j).card := by
      simp only [Finset.card_erase_of_mem (Finset.mem_univ j),
        Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨S, hSsub, hScard⟩ :=
      Finset.exists_subset_card_eq hkpred
    have hjS : j ∉ S := by
      intro hj
      have := hSsub hj
      simp at this
    let T := insert j S
    have hjT : j ∈ T := Finset.mem_insert_self j S
    have hTcard : T.card = k := by
      simp only [T, Finset.card_insert_of_notMem hjS, hScard]
      omega
    let y : Fin r → F := fun a => if a ∈ T then 0 else 1
    have hZy : Z y = T := by
      ext a
      simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and, y]
      by_cases ha : a ∈ T
      · simp [ha]
      · simp [ha]
    have hweighty : CoWeight y = k := by
      rw [← hZcard, hZy, hTcard]
    have hyB : y ∈ B := by
      rw [show y ∈ B ↔ y ∈ (B : Set (Fin r → F)) by rfl,
        hB_layer]
      exact hweighty
    have hsum : ∑ a ∈ T, m a = k := by
      rw [← hZy, hweighted y hyB, hκeq]
    have hrest :
        (T.erase j).card ≤ ∑ a ∈ T.erase j, m a := by
      calc
        (T.erase j).card = ∑ a ∈ T.erase j, 1 :=
          Finset.card_eq_sum_ones _
        _ ≤ ∑ a ∈ T.erase j, m a := by
          apply Finset.sum_le_sum
          intro a _
          exact hmpos a
    have herasecard : (T.erase j).card = k - 1 := by
      rw [Finset.card_erase_of_mem hjT, hTcard]
    have hsplit := Finset.sum_erase_add T m hjT
    have hmle : m j ≤ 1 := by
      omega
    have hmge : 1 ≤ m j := hmpos j
    omega
  have htriv_empty :
      {i : Fin C.rowCount | E.normal i = 0} = ∅ := by
    apply (Set.ncard_eq_zero).mp
    simpa only [t] using htzero
  have hnormal_nonzero (i : Fin C.rowCount) : E.normal i ≠ 0 := by
    intro hi
    have : i ∈ ({i : Fin C.rowCount | E.normal i = 0} : Set _) := hi
    rw [htriv_empty] at this
    exact this
  have hrows : C.rowCount = r := by
    have hz := hincidence (fun _ : Fin r => (0 : F))
    simpa [hnormal_nonzero, Z, hmone] using hz
  have hselected_bij : Function.Bijective E.selected := by
    apply (Fintype.bijective_iff_injective_and_card E.selected).2
    refine ⟨E.selected_injective, ?_⟩
    simp [hrows]
  have hproject_global_inj : Function.Injective project := by
    intro x y hxy
    funext i
    obtain ⟨j, rfl⟩ := hselected_bij.2 i
    exact congrFun hxy j
  have hproject_coweight (x : Fin C.rowCount → F) :
      CoWeight (project x) = CoWeight x := by
    unfold CoWeight
    apply Finset.card_bij
        (fun j (_ : j ∈ Finset.univ.filter fun a : Fin r =>
          project x a = 0) => E.selected j)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact hj
    · intro a _ b _ hab
      exact E.selected_injective hab
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨j, hj⟩ := hselected_bij.2 i
      refine ⟨j, ?_, hj⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, project]
      rw [hj]
      exact hi
  refine ⟨hrows, ?_⟩
  intro x
  constructor
  · intro hx
    have hpxB : project x ∈ B := by
      rw [hmemB]
      exact ⟨x, hx, rfl⟩
    rw [← hproject_coweight x]
    exact hallweight (project x) hpxB
  · intro hx
    have hpxB : project x ∈ B := by
      rw [show project x ∈ B ↔
          project x ∈ (B : Set (Fin r → F)) by rfl,
        hB_layer]
      change CoWeight (project x) = k
      rw [hproject_coweight]
      exact hx
    rw [hmemB] at hpxB
    obtain ⟨y, hy, hpy⟩ := hpxB
    have : y = x := hproject_global_inj hpy
    simpa [this] using hy
