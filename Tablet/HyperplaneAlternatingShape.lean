import Tablet.HyperplaneAltTerm

-- [TABLET NODE: HyperplaneAlternatingShape]
theorem HyperplaneAlternatingShape
    (q r k i : Nat) (hq : 2 ≤ q) (hi : i ≤ r) :
    (∀ a b c, a ≤ b → b ≤ c → c ≤ k →
        HyperplaneAltTerm q r k i a ≠ 0 →
        HyperplaneAltTerm q r k i c ≠ 0 →
        HyperplaneAltTerm q r k i b ≠ 0) ∧
      (∀ s, s < k →
        HyperplaneAltTerm q r k i s ≠ 0 →
        HyperplaneAltTerm q r k i (s + 1) ≠ 0 →
        HyperplaneAltTerm q r k i s *
            ((i - s) * (k - s) * (q - 1)) =
          HyperplaneAltTerm q r k i (s + 1) *
            ((s + 1) * ((r - i) - (k - s) + 1))) ∧
      ∃ t, t ≤ k ∧
        (∀ s, s < t →
          HyperplaneAltTerm q r k i s ≤
            HyperplaneAltTerm q r k i (s + 1)) ∧
        (∀ s, t ≤ s → s < k →
          HyperplaneAltTerm q r k i (s + 1) ≤
            HyperplaneAltTerm q r k i s) := by
-- BODY
  have hqm : q - 1 ≠ 0 := by omega
  have hsupport (s : Nat) :
      HyperplaneAltTerm q r k i s ≠ 0 ↔
        s ≤ k ∧ s ≤ i ∧ k - s ≤ r - i := by
    simp [HyperplaneAltTerm, hi, Nat.choose_ne_zero_iff, hqm]
  let leftCoeff : Nat → Nat :=
    fun s => (i - s) * (k - s) * (q - 1)
  let rightCoeff : Nat → Nat :=
    fun s => (s + 1) * ((r - i) - (k - s) + 1)
  have hadj (s : Nat) (hsk : s < k)
      (hs : HyperplaneAltTerm q r k i s ≠ 0)
      (hs1 : HyperplaneAltTerm q r k i (s + 1) ≠ 0) :
      HyperplaneAltTerm q r k i s * leftCoeff s =
        HyperplaneAltTerm q r k i (s + 1) * rightCoeff s := by
    rw [hsupport] at hs hs1
    unfold HyperplaneAltTerm
    rw [if_pos (show s ≤ k ∧ i ≤ r from ⟨hsk.le, hi⟩),
      if_pos (show s + 1 ≤ k ∧ i ≤ r from ⟨by omega, hi⟩)]
    have hchoosei := Nat.choose_succ_right_eq i s
    have hks : k - s = (k - (s + 1)) + 1 := by omega
    have hchooser := Nat.choose_succ_right_eq (r - i) (k - (s + 1))
    rw [← hks] at hchooser
    have hsub :
        (r - i) - (k - (s + 1)) = (r - i) - (k - s) + 1 := by
      omega
    rw [hsub] at hchooser
    rw [pow_succ]
    dsimp only [leftCoeff, rightCoeff]
    calc
      i.choose s * (r - i).choose (k - s) * (q - 1) ^ s *
            ((i - s) * (k - s) * (q - 1)) =
          (i.choose s * (i - s)) *
            ((r - i).choose (k - s) * (k - s)) *
            (q - 1) ^ s * (q - 1) := by
              ac_rfl
      _ = (i.choose (s + 1) * (s + 1)) *
            ((r - i).choose (k - (s + 1)) *
              ((r - i) - (k - s) + 1)) *
            (q - 1) ^ s * (q - 1) := by
              rw [hchoosei, hchooser]
      _ = i.choose (s + 1) * (r - i).choose (k - (s + 1)) *
            ((q - 1) ^ s * (q - 1)) *
            ((s + 1) * ((r - i) - (k - s) + 1)) := by
              ac_rfl
  constructor
  · intro a b c hab hbc hck ha hc
    rw [hsupport] at ha hc ⊢
    omega
  constructor
  · intro s hsk hs hs1
    exact hadj s hsk hs hs1
  · let low := k - (r - i)
    let high := min i k
    have hsupportInterval (s : Nat) :
        HyperplaneAltTerm q r k i s ≠ 0 ↔
          low ≤ s ∧ s ≤ high := by
      rw [hsupport]
      dsimp only [low, high]
      omega
    have hright_pos (s : Nat) : 0 < rightCoeff s := by
      dsimp only [rightCoeff]
      positivity
    have hleft_anti {a b : Nat} (hab : a ≤ b) :
        leftCoeff b ≤ leftCoeff a := by
      dsimp only [leftCoeff]
      exact Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.sub_le_sub_left hab i)
          (Nat.sub_le_sub_left hab k))
        (le_refl (q - 1))
    have hright_mono {a b : Nat} (hab : a ≤ b) :
        rightCoeff a ≤ rightCoeff b := by
      dsimp only [rightCoeff]
      exact Nat.mul_le_mul (by omega)
        (Nat.add_le_add_right
          (Nat.sub_le_sub_left (Nat.sub_le_sub_left hab k) (r - i)) 1)
    have hstep_up (s : Nat) (hsk : s < k)
        (hs : HyperplaneAltTerm q r k i s ≠ 0)
        (hs1 : HyperplaneAltTerm q r k i (s + 1) ≠ 0)
        (hcoeff : rightCoeff s ≤ leftCoeff s) :
        HyperplaneAltTerm q r k i s ≤
          HyperplaneAltTerm q r k i (s + 1) := by
      have hleft_pos : 0 < leftCoeff s :=
        lt_of_lt_of_le (hright_pos s) hcoeff
      apply Nat.le_of_mul_le_mul_right _ hleft_pos
      rw [hadj s hsk hs hs1]
      exact Nat.mul_le_mul_left _ hcoeff
    have hstep_down (s : Nat) (hsk : s < k)
        (hs : HyperplaneAltTerm q r k i s ≠ 0)
        (hs1 : HyperplaneAltTerm q r k i (s + 1) ≠ 0)
        (hcoeff : leftCoeff s < rightCoeff s) :
        HyperplaneAltTerm q r k i (s + 1) ≤
          HyperplaneAltTerm q r k i s := by
      apply Nat.le_of_mul_le_mul_right _ (hright_pos s)
      rw [← hadj s hsk hs hs1]
      exact Nat.mul_le_mul_left _ (Nat.le_of_lt hcoeff)
    by_cases hcross :
        ∃ s, low ≤ s ∧ s < high ∧ leftCoeff s < rightCoeff s
    · let t := Nat.find hcross
      have htspec :
          low ≤ t ∧ t < high ∧ leftCoeff t < rightCoeff t :=
        Nat.find_spec hcross
      have hhighk : high ≤ k := by
        dsimp only [high]
        omega
      refine ⟨t, le_trans htspec.2.1.le hhighk, ?_, ?_⟩
      · intro s hst
        have hshigh : s < high := lt_trans hst htspec.2.1
        have hsk : s < k := lt_of_lt_of_le hshigh hhighk
        by_cases hslow : s < low
        · have hz : HyperplaneAltTerm q r k i s = 0 := by
            by_contra hn
            have hdata := (hsupportInterval s).1 (fun heq => hn heq)
            omega
          simp [hz]
        · have hs : HyperplaneAltTerm q r k i s ≠ 0 := by
            rw [hsupportInterval]
            omega
          have hs1 : HyperplaneAltTerm q r k i (s + 1) ≠ 0 := by
            rw [hsupportInterval]
            omega
          apply hstep_up s hsk hs hs1
          have hn := Nat.find_min hcross hst
          omega
      · intro s hts hsk
        by_cases hhighs : high ≤ s
        · have hz : HyperplaneAltTerm q r k i (s + 1) = 0 := by
            by_contra hn
            have hdata :=
              (hsupportInterval (s + 1)).1 (fun heq => hn heq)
            omega
          simp [hz]
        · have hs : HyperplaneAltTerm q r k i s ≠ 0 := by
            rw [hsupportInterval]
            omega
          have hs1 : HyperplaneAltTerm q r k i (s + 1) ≠ 0 := by
            rw [hsupportInterval]
            omega
          apply hstep_down s hsk hs hs1
          exact lt_of_le_of_lt (hleft_anti hts)
            (lt_of_lt_of_le htspec.2.2 (hright_mono hts))
    · have hhighk : high ≤ k := by
        dsimp only [high]
        omega
      refine ⟨high, hhighk, ?_, ?_⟩
      · intro s hshigh
        have hsk : s < k := lt_of_lt_of_le hshigh hhighk
        by_cases hslow : s < low
        · have hz : HyperplaneAltTerm q r k i s = 0 := by
            by_contra hn
            have hdata := (hsupportInterval s).1 (fun heq => hn heq)
            omega
          simp [hz]
        · have hs : HyperplaneAltTerm q r k i s ≠ 0 := by
            rw [hsupportInterval]
            omega
          have hs1 : HyperplaneAltTerm q r k i (s + 1) ≠ 0 := by
            rw [hsupportInterval]
            omega
          apply hstep_up s hsk hs hs1
          have hn : ¬leftCoeff s < rightCoeff s := by
            intro hlt
            exact hcross ⟨s, by omega, hshigh, hlt⟩
          omega
      · intro s hhighs hsk
        have hz : HyperplaneAltTerm q r k i (s + 1) = 0 := by
          by_contra hn
          have hdata :=
            (hsupportInterval (s + 1)).1 (fun heq => hn heq)
          omega
        simp [hz]
