import Tablet.CoWeightLayerSize

-- [TABLET NODE: CoWeightLayerEstimates]
theorem CoWeightLayerEstimates
    (q r k : Nat) (hq : 3 ≤ q) (hk : 1 ≤ k)
    (hlarge : 3 * q ^ 2 * k ≤ r) :
    (∑ j ∈ Finset.range (k + 1),
        CoWeightLayerSize q (r - 1) j) <
        CoWeightLayerSize q r k ∧
      (∀ j, j < k →
        CoWeightLayerSize q r j <
          CoWeightLayerSize q r (j + 1)) ∧
      (∀ κ, κ ≤ k →
        CoWeightLayerSize q r κ ≤ CoWeightLayerSize q r k) ∧
      (∀ κ, κ ≤ k →
        (∑ j ∈ Finset.range κ, CoWeightLayerSize q r j) ≤
          if κ = 0 then 0
          else 2 * CoWeightLayerSize q r (κ - 1)) ∧
      (∀ κ, 1 ≤ κ → κ ≤ k →
        q * (q - 1) *
            (2 * CoWeightLayerSize q r (κ - 1)) <
          (q - 2) * CoWeightLayerSize q r κ) := by
-- BODY
  have hq1 : 1 ≤ q - 1 := by omega
  have hk_r : k < r := by
    have hqpow : 0 < q ^ 2 := pow_pos (by omega) _
    have hkr : k < 3 * q ^ 2 * k := by nlinarith
    omega
  have layer_pos (n j : Nat) (hj : j ≤ n) :
      0 < CoWeightLayerSize q n j := by
    unfold CoWeightLayerSize
    exact Nat.mul_pos (Nat.choose_pos hj) (pow_pos hq1 _)
  have adjacent (n j : Nat) (hj : j < n) :
      (j + 1) * (q - 1) * CoWeightLayerSize q n (j + 1) =
        (n - j) * CoWeightLayerSize q n j := by
    unfold CoWeightLayerSize
    have hsub : n - (j + 1) + 1 = n - j := by omega
    calc
      (j + 1) * (q - 1) *
          (n.choose (j + 1) * (q - 1) ^ (n - (j + 1))) =
          (n.choose (j + 1) * (j + 1)) *
            (q - 1) ^ (n - (j + 1) + 1) := by
              rw [pow_succ]
              ring
      _ = (n.choose j * (n - j)) * (q - 1) ^ (n - j) := by
            rw [Nat.choose_succ_right_eq, hsub]
      _ = (n - j) * (n.choose j * (q - 1) ^ (n - j)) := by ring
  have hpoly :
      2 * q * (q - 1) ^ 2 < (q - 2) * (3 * q ^ 2 - 1) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
    have hexpand :
        3 * (3 + d) ^ 2 = 3 * d ^ 2 + 18 * d + 27 := by ring
    rw [hexpand]
    norm_num [pow_two]
    have hdsub : 3 + d - 2 = d + 1 := by omega
    rw [hdsub]
    have hid :
        (d + 1) * (3 * (d * d) + 18 * d + 26) =
          2 * (3 + d) * ((2 + d) * (2 + d)) +
            (d ^ 3 + 7 * d ^ 2 + 12 * d + 2) := by ring
    rw [hid]
    omega
  have hlinear_coeff : q + 1 ≤ 3 * q ^ 2 := by
    nlinarith [sq_nonneg (q : Int)]
  have hlinear_budget : q * k + k ≤ r := by
    have hm := Nat.mul_le_mul_right k hlinear_coeff
    calc
      q * k + k = (q + 1) * k := by ring
      _ ≤ (3 * q ^ 2) * k := hm
      _ = 3 * q ^ 2 * k := by ring
      _ ≤ r := hlarge
  have hdouble_coeff : 2 * (q - 1) + 1 ≤ 3 * q ^ 2 := by
    have hq_sq : q ≤ q ^ 2 := by nlinarith
    calc
      2 * (q - 1) + 1 ≤ 2 * q + 1 := by omega
      _ ≤ 3 * q := by omega
      _ ≤ 3 * q ^ 2 := Nat.mul_le_mul_left 3 hq_sq
  have hdouble_budget : 2 * (q - 1) * k + k ≤ r := by
    have hm := Nat.mul_le_mul_right k hdouble_coeff
    calc
      2 * (q - 1) * k + k = (2 * (q - 1) + 1) * k := by ring
      _ ≤ (3 * q ^ 2) * k := hm
      _ = 3 * q ^ 2 * k := by ring
      _ ≤ r := hlarge
  have layer_increases (j : Nat) (hj : j < k) :
      CoWeightLayerSize q r j <
        CoWeightLayerSize q r (j + 1) := by
    have hjr : j < r := by omega
    have hcoef : (j + 1) * (q - 1) < r - j := by
      have hfirst :
          (j + 1) * (q - 1) < (j + 1) * q :=
        Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      have hsecond : (j + 1) * q ≤ k * q :=
        Nat.mul_le_mul_right q (by omega)
      have hprod : (j + 1) * (q - 1) < q * k := by
        calc
          (j + 1) * (q - 1) < (j + 1) * q := hfirst
          _ ≤ k * q := hsecond
          _ = q * k := by ring
      omega
    have hpos := layer_pos r j (by omega)
    have heq := adjacent r j hjr
    by_contra hnot
    have hle :
        CoWeightLayerSize q r (j + 1) ≤
          CoWeightLayerSize q r j := Nat.le_of_not_lt hnot
    have :
        (j + 1) * (q - 1) *
              CoWeightLayerSize q r (j + 1) <
            (r - j) * CoWeightLayerSize q r j := by
      calc
        (j + 1) * (q - 1) *
              CoWeightLayerSize q r (j + 1) ≤
            (j + 1) * (q - 1) *
              CoWeightLayerSize q r j :=
          Nat.mul_le_mul_left _ hle
        _ < (r - j) * CoWeightLayerSize q r j :=
          Nat.mul_lt_mul_of_pos_right hcoef hpos
    omega
  have reverse_double
      (n j : Nat) (hj : 1 ≤ j) (hjn : j ≤ n)
      (hcoef : 2 * j * (q - 1) ≤ n - j + 1) :
      2 * CoWeightLayerSize q n (j - 1) ≤
        CoWeightLayerSize q n j := by
    have hjpred : j - 1 + 1 = j := by omega
    have hnsub : n - (j - 1) = n - j + 1 := by omega
    have heq := adjacent n (j - 1) (by omega)
    rw [hjpred, hnsub] at heq
    have hfactor : 0 < j * (q - 1) :=
      Nat.mul_pos (by omega) (by omega)
    apply Nat.le_of_mul_le_mul_left (c := j * (q - 1)) _ hfactor
    calc
      j * (q - 1) *
            (2 * CoWeightLayerSize q n (j - 1)) =
          (2 * j * (q - 1)) *
            CoWeightLayerSize q n (j - 1) := by ring
      _ ≤ (n - j + 1) * CoWeightLayerSize q n (j - 1) :=
        Nat.mul_le_mul_right _ hcoef
      _ = j * (q - 1) * CoWeightLayerSize q n j := heq.symm
  have reverse_double_r (j : Nat) (hj : 1 ≤ j) (hjk : j ≤ k) :
      2 * CoWeightLayerSize q r (j - 1) ≤
        CoWeightLayerSize q r j := by
    apply reverse_double r j hj (by omega)
    have hmul := Nat.mul_le_mul_right (q - 1) hjk
    have hsum : 2 * j * (q - 1) + j ≤ r := by
      nlinarith [hdouble_budget, hmul]
    omega
  have reverse_double_pred (j : Nat) (hj : 1 ≤ j) (hjk : j ≤ k) :
      2 * CoWeightLayerSize q (r - 1) (j - 1) ≤
        CoWeightLayerSize q (r - 1) j := by
    have hjpredr : j ≤ r - 1 := by omega
    apply reverse_double (r - 1) j hj hjpredr
    have hmul := Nat.mul_le_mul_right (q - 1) hjk
    have hsum : 2 * j * (q - 1) + j ≤ r := by
      nlinarith [hdouble_budget, hmul]
    have hrpos : 1 ≤ r := by omega
    omega
  have prefix_two (n m : Nat)
      (hratio : ∀ j, 1 ≤ j → j ≤ m →
        2 * CoWeightLayerSize q n (j - 1) ≤
          CoWeightLayerSize q n j) :
      ∀ κ, κ ≤ m + 1 →
        (∑ j ∈ Finset.range κ, CoWeightLayerSize q n j) ≤
          if κ = 0 then 0
          else 2 * CoWeightLayerSize q n (κ - 1) := by
    intro κ
    induction κ with
    | zero =>
        intro _
        simp
    | succ κ ih =>
        intro hκ
        rw [Finset.sum_range_succ, if_neg (Nat.succ_ne_zero κ)]
        by_cases hzero : κ = 0
        · subst κ
          simp
          omega
        · have hih := ih (by omega)
          rw [if_neg hzero] at hih
          have hratioκ := hratio κ (by omega) (by omega)
          have hadd :=
            Nat.add_le_add_right hih (CoWeightLayerSize q n κ)
          calc
            (∑ j ∈ Finset.range κ, CoWeightLayerSize q n j) +
                  CoWeightLayerSize q n κ ≤
                2 * CoWeightLayerSize q n (κ - 1) +
                  CoWeightLayerSize q n κ := hadd
            _ ≤ CoWeightLayerSize q n κ +
                  CoWeightLayerSize q n κ :=
              Nat.add_le_add_right hratioκ _
            _ = 2 * CoWeightLayerSize q n κ := by ring
  have layer_max (κ : Nat) (hκ : κ ≤ k) :
      CoWeightLayerSize q r κ ≤ CoWeightLayerSize q r k := by
    exact Nat.le_induction (m := κ)
      (P := fun n _ =>
        n ≤ k → CoWeightLayerSize q r κ ≤ CoWeightLayerSize q r n)
      (fun _ => Nat.le_refl _)
      (fun n hκn ih hnk =>
        (ih (by omega)).trans (Nat.le_of_lt (layer_increases n (by omega))))
      k hκ (Nat.le_refl _)
  have vertical :
      r * (q - 1) * CoWeightLayerSize q (r - 1) k =
        (r - k) * CoWeightLayerSize q r k := by
    unfold CoWeightLayerSize
    have hrpred : r - 1 + 1 = r := by omega
    have hexp : (r - 1 - k) + 1 = r - k := by omega
    have hchoose := Nat.choose_mul_succ_eq (r - 1) k
    rw [hrpred] at hchoose
    calc
      r * (q - 1) *
            ((r - 1).choose k * (q - 1) ^ (r - 1 - k)) =
          ((r - 1).choose k * r) *
            (q - 1) ^ ((r - 1 - k) + 1) := by
              rw [pow_succ]
              ring
      _ = (r.choose k * (r - k)) * (q - 1) ^ (r - k) := by
            rw [hchoose, hexp]
      _ = (r - k) * (r.choose k * (q - 1) ^ (r - k)) := by ring
  have htwo_vertical :
      2 * CoWeightLayerSize q (r - 1) k <
        CoWeightLayerSize q r k := by
    have hqtwo : 2 ≤ q - 1 := by omega
    have hcoef : 2 * (r - k) < r * (q - 1) := by
      have hstrict : 2 * (r - k) < 2 * r := by omega
      have hweak : 2 * r ≤ (q - 1) * r :=
        Nat.mul_le_mul_right r hqtwo
      nlinarith
    have hpos := layer_pos r k (by omega)
    apply Nat.lt_of_mul_lt_mul_left
    calc
      r * (q - 1) *
            (2 * CoWeightLayerSize q (r - 1) k) =
          2 * (r * (q - 1) *
            CoWeightLayerSize q (r - 1) k) := by ring
      _ = 2 * ((r - k) * CoWeightLayerSize q r k) := by
            rw [vertical]
      _ = 2 * (r - k) * CoWeightLayerSize q r k := by ring
      _ < r * (q - 1) * CoWeightLayerSize q r k :=
        Nat.mul_lt_mul_of_pos_right hcoef hpos
  have first_estimate :
      (∑ j ∈ Finset.range (k + 1),
          CoWeightLayerSize q (r - 1) j) <
        CoWeightLayerSize q r k := by
    have hp := prefix_two (r - 1) k reverse_double_pred (k + 1)
      (Nat.le_refl _)
    have hp' :
        (∑ j ∈ Finset.range (k + 1),
            CoWeightLayerSize q (r - 1) j) ≤
          2 * CoWeightLayerSize q (r - 1) k := by
      simpa using hp
    exact hp'.trans_lt htwo_vertical
  have current_prefix (κ : Nat) (hκ : κ ≤ k) :
      (∑ j ∈ Finset.range κ, CoWeightLayerSize q r j) ≤
        if κ = 0 then 0
        else 2 * CoWeightLayerSize q r (κ - 1) :=
    prefix_two r k reverse_double_r κ (by omega)
  have final_estimate (κ : Nat) (hκpos : 1 ≤ κ) (hκk : κ ≤ k) :
      q * (q - 1) *
          (2 * CoWeightLayerSize q r (κ - 1)) <
        (q - 2) * CoWeightLayerSize q r κ := by
    have hthree : 3 * q ^ 2 * κ ≤ r := by
      calc
        3 * q ^ 2 * κ ≤ 3 * q ^ 2 * k :=
          Nat.mul_le_mul_left (3 * q ^ 2) hκk
        _ ≤ r := hlarge
    have hcoefpos : 1 ≤ 3 * q ^ 2 := by
      have hqpow : 0 < q ^ 2 := pow_pos (by omega) _
      nlinarith
    have hsplit :
        (3 * q ^ 2 - 1) * κ + κ = 3 * q ^ 2 * κ := by
      calc
        (3 * q ^ 2 - 1) * κ + κ =
            (3 * q ^ 2 - 1) * κ + 1 * κ := by simp
        _ = ((3 * q ^ 2 - 1) + 1) * κ := by
          rw [Nat.add_mul]
        _ = 3 * q ^ 2 * κ := by
          rw [Nat.sub_add_cancel hcoefpos]
    have htail : (3 * q ^ 2 - 1) * κ ≤ r - κ + 1 := by
      omega
    have hscaled_poly :=
      Nat.mul_lt_mul_of_pos_right hpoly (by omega : 0 < κ)
    have hnum :
        2 * q * (q - 1) * (κ * (q - 1)) <
          (q - 2) * (r - κ + 1) := by
      calc
        2 * q * (q - 1) * (κ * (q - 1)) =
            (2 * q * (q - 1) ^ 2) * κ := by ring
        _ < ((q - 2) * (3 * q ^ 2 - 1)) * κ := hscaled_poly
        _ = (q - 2) * ((3 * q ^ 2 - 1) * κ) := by ring
        _ ≤ (q - 2) * (r - κ + 1) :=
          Nat.mul_le_mul_left (q - 2) htail
    have hκpred : κ - 1 + 1 = κ := by omega
    have hrsub : r - (κ - 1) = r - κ + 1 := by omega
    have heq := adjacent r (κ - 1) (by omega)
    rw [hκpred, hrsub] at heq
    have hprevpos := layer_pos r (κ - 1) (by omega)
    have hscaled :=
      Nat.mul_lt_mul_of_pos_right hnum hprevpos
    apply Nat.lt_of_mul_lt_mul_left (a := κ * (q - 1))
    calc
      κ * (q - 1) *
            (q * (q - 1) *
              (2 * CoWeightLayerSize q r (κ - 1))) =
          (2 * q * (q - 1) * (κ * (q - 1))) *
            CoWeightLayerSize q r (κ - 1) := by ring
      _ < ((q - 2) * (r - κ + 1)) *
            CoWeightLayerSize q r (κ - 1) := hscaled
      _ = κ * (q - 1) *
            ((q - 2) * CoWeightLayerSize q r κ) := by
          calc
            ((q - 2) * (r - κ + 1)) *
                  CoWeightLayerSize q r (κ - 1) =
                (q - 2) * ((r - κ + 1) *
                  CoWeightLayerSize q r (κ - 1)) := by ring
            _ = (q - 2) * (κ * (q - 1) *
                  CoWeightLayerSize q r κ) := by rw [← heq]
            _ = κ * (q - 1) *
                  ((q - 2) * CoWeightLayerSize q r κ) := by ring
  exact ⟨first_estimate, layer_increases, layer_max, current_prefix,
    final_estimate⟩
