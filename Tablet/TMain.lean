import Tablet.IsShiftedProfile
import Tablet.OrdinaryOneListNonsingletonCase
import Tablet.OrdinaryShiftedSingletonCase
import Tablet.OrdinarySingletonNonshiftedCase
import Mathlib.Tactic

-- [TABLET NODE: TMain]
theorem TMain {s : Nat} (k labelCard : Fin s → Nat) (hs : 0 < s)
    (hk : ∀ i, 0 < k i) (hlabelCard : ∀ i, 0 < labelCard i)
    (hregime : s = 1 ∨ ∀ i, labelCard i = 1) :
    ∃ Q : Nat, 1 ≤ Q ∧
      ∀ (F : Type) [inst : Field F] (L : LabelFamily F s),
        (∀ i, (L.labels i).card = labelCard i) →
        ∀ r, Q ≤ r →
          (IsShiftedProfile L k →
            ProfileExtremal L r {h | h = k} =
                ProfileMultinomial (r + 1) k ∧
              ∀ C : VectorFamily F,
                LinearRank C ≤ r →
                (∀ x ∈ C.columns, IsProfile L k x) →
                C.columns.card =
                    ProfileExtremal L r {h | h = k} →
                (SupportRows C).card = r + 1) ∧
          (¬ IsShiftedProfile L k →
            ProfileExtremal L r {h | h = k} =
                ProfileMultinomial r k * LabelProduct L k ∧
              ∀ C : VectorFamily F,
                LinearRank C ≤ r →
                (∀ x ∈ C.columns, IsProfile L k x) →
                C.columns.card =
                    ProfileExtremal L r {h | h = k} →
                (SupportRows C).card = r) := by
-- BODY
  obtain ⟨Qsingleton, hQsingleton, hsingleton⟩ :=
    OrdinarySingletonNonshiftedCase k labelCard hs hk hlabelCard
  obtain ⟨Qone, hQone, hone⟩ :=
    OrdinaryOneListNonsingletonCase k labelCard hs hk hlabelCard
  obtain ⟨Qshifted, hQshifted, hshifted⟩ :=
    OrdinaryShiftedSingletonCase k labelCard hs hk hlabelCard
  let Q := max Qshifted (max Qsingleton Qone)
  refine ⟨Q, ?_, ?_⟩
  · dsimp [Q]
    omega
  intro F _ L hcard r hr
  have hrSingleton : Qsingleton ≤ r := by
    dsimp [Q] at hr
    omega
  have hrOne : Qone ≤ r := by
    dsimp [Q] at hr
    omega
  have hrShifted : Qshifted ≤ r := by
    dsimp [Q] at hr
    omega
  constructor
  · intro hIsShifted
    exact hshifted F L hcard hIsShifted r hrShifted
  · intro hNotShifted
    classical
    by_cases hallSingleton : ∀ i, labelCard i = 1
    · have hexistsLabel :
          ∀ i, ∃ ell : F, L.labels i = {ell} := by
        intro i
        apply Finset.card_eq_one.mp
        calc
          (L.labels i).card = labelCard i := hcard i
          _ = 1 := hallSingleton i
      choose ell hlabels using hexistsLabel
      have hweight : ∑ i, (k i : F) * ell i ≠ 0 := by
        intro hzero
        exact hNotShifted ⟨ell, hlabels, hzero⟩
      exact
        hsingleton F L hcard hallSingleton ell hlabels hweight r
          hrSingleton
    · have hsOne : s = 1 := by
        rcases hregime with hsOne | hall
        · exact hsOne
        · exact False.elim (hallSingleton hall)
      have hmore : ∃ i, 1 < labelCard i := by
        rw [Classical.not_forall] at hallSingleton
        obtain ⟨i, hi⟩ := hallSingleton
        have hpos := hlabelCard i
        exact ⟨i, by omega⟩
      exact hone F L hcard hsOne hmore r hrOne
