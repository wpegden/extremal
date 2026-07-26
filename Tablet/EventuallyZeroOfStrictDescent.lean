import Tablet.Preamble

-- [TABLET NODE: EventuallyZeroOfStrictDescent]
theorem EventuallyZeroOfStrictDescent (a : Nat → Nat) (Q : Nat)
    (hmono : ∀ n, Q ≤ n → a (n + 1) ≤ a n)
    (hflat : ∀ n, Q ≤ n → a (n + 1) = a n → a (n + 1) = 0) :
    ∀ n, Q + a Q ≤ n → a n = 0 := by
-- BODY
  have htail : ∀ p q, Q ≤ p → p ≤ q → a q ≤ a p := by
    intro p q hp hpq
    induction q, hpq using Nat.le_induction with
    | base => exact le_rfl
    | succ q hpq ih =>
        exact (hmono q (hp.trans hpq)).trans ih
  suffices hmain : ∀ v Q', Q ≤ Q' → a Q' = v →
      ∀ n, Q' + v ≤ n → a n = 0 by
    exact hmain (a Q) Q le_rfl rfl
  intro v
  induction v using Nat.strong_induction_on with
  | h v ih =>
      intro Q' hQQ' hv n hn
      by_cases hvzero : v = 0
      · have haQ' : a Q' = 0 := hv.trans hvzero
        exact Nat.eq_zero_of_le_zero
          (htail Q' n hQQ' (by omega) |>.trans_eq haQ')
      · have hstep := hmono Q' hQQ'
        by_cases heq : a (Q' + 1) = a Q'
        · have hz := hflat Q' hQQ' heq
          exact Nat.eq_zero_of_le_zero
            ((htail (Q' + 1) n (by omega) (by omega)).trans_eq hz)
        · have hlt : a (Q' + 1) < v := by
            rw [← hv]
            exact lt_of_le_of_ne hstep heq
          apply ih (a (Q' + 1)) hlt (Q' + 1) (by omega) rfl n
          omega
