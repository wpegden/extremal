import Tablet.HyperplaneAltTerm

-- [TABLET NODE: HyperplaneAlternatingTermBound]
theorem HyperplaneAlternatingTermBound
    (q r k i : Nat) (hq : 2 ≤ q) (hi2 : 2 ≤ i) (hir : i ≤ r)
    (hlarge : 2 * (q - 1) * k ≤ r) :
    ∀ s, s ≤ k →
      HyperplaneAltTerm q r k i s ≤
        r.choose k * (q - 1) ^ (i - 2) := by
-- BODY
  have ha : 1 ≤ q - 1 := by omega
  have choose_scale :
      ∀ (c : Nat), 1 ≤ c → c * k ≤ r →
        ∀ j, c ^ j * k.choose j ≤ r.choose j := by
    intro c hc hck
    have hkr : k ≤ r := by
      calc
        k = 1 * k := by simp
        _ ≤ c * k := Nat.mul_le_mul_right k hc
        _ ≤ r := hck
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        have hstep : c * (k - j) ≤ r - j := by
          by_cases hjk : j ≤ k
          · have hjr : j ≤ r := hjk.trans hkr
            have hkeq : k - j + j = k := Nat.sub_add_cancel hjk
            have hreq : r - j + j = r := Nat.sub_add_cancel hjr
            have hjcj : j ≤ c * j := by
              calc
                j = 1 * j := by simp
                _ ≤ c * j := Nat.mul_le_mul_right j hc
            nlinarith
          · simp [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hjk))]
        have hmulSucc :
            (c ^ (j + 1) * k.choose (j + 1)) * (j + 1) ≤
              r.choose (j + 1) * (j + 1) := by
          calc
            (c ^ (j + 1) * k.choose (j + 1)) * (j + 1) =
                c ^ (j + 1) * (k.choose (j + 1) * (j + 1)) := by
                  ac_rfl
            _ = c * (c ^ j * k.choose j) * (k - j) := by
                  rw [pow_succ, Nat.choose_succ_right_eq]
                  ac_rfl
            _ ≤ c * r.choose j * (k - j) := by gcongr
            _ = r.choose j * (c * (k - j)) := by ac_rfl
            _ ≤ r.choose j * (r - j) := by gcongr
            _ = r.choose (j + 1) * (j + 1) :=
                  (Nat.choose_succ_right_eq r j).symm
        exact Nat.le_of_mul_le_mul_right hmulSucc (by omega)
  intro s hs
  by_cases hsi : s ≤ i
  · by_cases hks : k - s ≤ r - i
    · rw [HyperplaneAltTerm, if_pos ⟨hs, hir⟩]
      by_cases hsmall : s ≤ i - 2
      · have hmem :
            (s, k - s) ∈ Finset.antidiagonal k := by
              simp [Finset.mem_antidiagonal, Nat.add_sub_of_le hs]
        have hcoeff :
            i.choose s * (r - i).choose (k - s) ≤ r.choose k := by
          have hv := Nat.add_choose_eq i (r - i) k
          rw [Nat.add_sub_of_le hir] at hv
          rw [hv]
          exact Finset.single_le_sum
            (f := fun ij =>
              i.choose ij.1 * (r - i).choose ij.2)
            (fun _ _ => Nat.zero_le _) hmem
        have hpow : (q - 1) ^ s ≤ (q - 1) ^ (i - 2) :=
          pow_le_pow_right' ha hsmall
        exact Nat.mul_le_mul hcoeff hpow
      · have hs_cases : s = i - 1 ∨ s = i := by omega
        rcases hs_cases with hs_eq | hs_eq
        · subst s
          have hik1 : i - 1 ≤ k := hs
          have hscale_base : 2 * (q - 1) * k ≤ r := hlarge
          have hscaled :=
            choose_scale (2 * (q - 1)) (by nlinarith) hscale_base (i - 1)
          have htwo : i ≤ 2 ^ (i - 1) := by
            have hpow : i - 1 < 2 ^ (i - 1) := Nat.lt_two_pow_self
            omega
          have hapos : q - 1 ≤ (q - 1) ^ (i - 1) := by
            simpa using pow_le_pow_right' ha (show 1 ≤ i - 1 by omega)
          have hia :
              i * (q - 1) ≤ (2 * (q - 1)) ^ (i - 1) := by
            calc
              i * (q - 1) ≤ 2 ^ (i - 1) * (q - 1) ^ (i - 1) :=
                Nat.mul_le_mul htwo hapos
              _ = (2 * (q - 1)) ^ (i - 1) := by rw [mul_pow]
          have hchoose :
              i * (q - 1) * k.choose (i - 1) ≤
                r.choose (i - 1) := by
            calc
              i * (q - 1) * k.choose (i - 1) ≤
                  (2 * (q - 1)) ^ (i - 1) * k.choose (i - 1) := by
                    gcongr
              _ ≤ r.choose (i - 1) := hscaled
          have htop :
              (r - i).choose (k - (i - 1)) ≤
                (r - (i - 1)).choose (k - (i - 1)) := by
            apply Nat.choose_le_choose
            omega
          have hmul :
              (i * (r - i).choose (k - (i - 1)) *
                    (q - 1) ^ (i - 1)) *
                  k.choose (i - 1) ≤
                (r.choose k * (q - 1) ^ (i - 2)) *
                  k.choose (i - 1) := by
            have hchoose_mul := Nat.choose_mul (n := r) (k := k) hik1
            have hpow_split :
                (q - 1) ^ (i - 1) =
                  (q - 1) * (q - 1) ^ (i - 2) := by
              rw [show i - 1 = (i - 2) + 1 by omega, pow_succ]
              ac_rfl
            rw [hpow_split]
            calc
              (i * (r - i).choose (k - (i - 1)) *
                    ((q - 1) * (q - 1) ^ (i - 2))) *
                  k.choose (i - 1) =
                  (i * (q - 1) * k.choose (i - 1)) *
                    (r - i).choose (k - (i - 1)) *
                    (q - 1) ^ (i - 2) := by ac_rfl
              _ ≤ r.choose (i - 1) *
                    (r - i).choose (k - (i - 1)) *
                    (q - 1) ^ (i - 2) := by gcongr
              _ ≤ r.choose (i - 1) *
                    (r - (i - 1)).choose (k - (i - 1)) *
                    (q - 1) ^ (i - 2) := by gcongr
              _ = (r.choose k * (q - 1) ^ (i - 2)) *
                    k.choose (i - 1) := by
                rw [← hchoose_mul]
                ac_rfl
          have hcancel :=
            Nat.le_of_mul_le_mul_right hmul (Nat.choose_pos hik1)
          have hchoose_pred : i.choose (i - 1) = i := by
            have hi_eq : (i - 1) + 1 = i := by omega
            calc
              i.choose (i - 1) =
                  ((i - 1) + 1).choose (i - 1) :=
                    congrArg (fun n => n.choose (i - 1)) hi_eq.symm
              _ = (i - 1) + 1 := Nat.choose_succ_self_right (i - 1)
              _ = i := hi_eq
          simpa only [hchoose_pred] using hcancel
        · subst s
          have hik : i ≤ k := hs
          have hscale_base : (q - 1) * k ≤ r := by nlinarith
          have hscaled := choose_scale (q - 1) ha hscale_base i
          have hpow2 : (q - 1) ^ 2 ≤ (q - 1) ^ i :=
            pow_le_pow_right' ha hi2
          have hchoose :
              (q - 1) ^ 2 * k.choose i ≤ r.choose i := by
            calc
              (q - 1) ^ 2 * k.choose i ≤
                  (q - 1) ^ i * k.choose i := by gcongr
              _ ≤ r.choose i := hscaled
          have hchoose_mul := Nat.choose_mul (n := r) (k := k) hik
          have hmul :
              ((r - i).choose (k - i) * (q - 1) ^ i) *
                  k.choose i ≤
                (r.choose k * (q - 1) ^ (i - 2)) *
                  k.choose i := by
            have hpow_split :
                (q - 1) ^ i =
                  (q - 1) ^ 2 * (q - 1) ^ (i - 2) := by
              rw [← pow_add]
              congr 1
              omega
            rw [hpow_split]
            calc
              ((r - i).choose (k - i) *
                    ((q - 1) ^ 2 * (q - 1) ^ (i - 2))) *
                  k.choose i =
                  ((q - 1) ^ 2 * k.choose i) *
                    (r - i).choose (k - i) *
                    (q - 1) ^ (i - 2) := by ac_rfl
              _ ≤ r.choose i * (r - i).choose (k - i) *
                    (q - 1) ^ (i - 2) := by gcongr
              _ = (r.choose k * (q - 1) ^ (i - 2)) *
                    k.choose i := by
                rw [← hchoose_mul]
                ac_rfl
          have hcancel :=
            Nat.le_of_mul_le_mul_right hmul (Nat.choose_pos hik)
          simpa only [Nat.choose_self, Nat.one_mul] using hcancel
    · rw [HyperplaneAltTerm, if_pos ⟨hs, hir⟩,
        Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hks)]
      simp
  · rw [HyperplaneAltTerm, if_pos ⟨hs, hir⟩,
      Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hsi)]
    simp
