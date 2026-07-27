import Tablet.ActiveLabelCard
import Tablet.ActiveLabelFamily
import Tablet.ActiveProfile
import Tablet.ActiveProfileExactEquiv
import Tablet.ActiveProfileProperties
import Tablet.ActiveProfileShiftedEquiv
import Tablet.ExactProfileCount
import Tablet.ProfileExtremal
import Tablet.SupportRows
import Tablet.TMain
import Mathlib.Tactic

-- [TABLET NODE: TMainNonzero]
theorem TMainNonzero {s : Nat} (k labelCard : Fin s → Nat)
    (htotal : 0 < ∑ i, k i)
    (hlabelCard : ∀ i, 0 < labelCard i)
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
  classical
  obtain ⟨hactive, hkactive, hcardActive, hsOne, hsingleton⟩ :=
    ActiveProfileProperties k labelCard htotal hlabelCard
  have hregimeActive :
      Fintype.card (ActiveProfileIndex k) = 1 ∨
        ∀ j, ActiveLabelCard labelCard k j = 1 := by
    rcases hregime with hs | hall
    · exact Or.inl ((hsOne hs).2)
    · exact Or.inr (hsingleton hall)
  obtain ⟨Q, hQ, hmain⟩ :=
    TMain (ActiveProfile k) (ActiveLabelCard labelCard k)
      hactive hkactive hcardActive hregimeActive
  refine ⟨Q, hQ, ?_⟩
  intro F _ L hLcard r hr
  have hLcardActive :
      ∀ j, ((ActiveLabelFamily L k).labels j).card =
        ActiveLabelCard labelCard k j := by
    intro j
    simp only [ActiveLabelFamily, ActiveLabelCard]
    exact hLcard (ActiveProfileReindex k j).1
  have hlabelRegime :
      s = 1 ∨ ∀ i, (L.labels i).card = 1 := by
    rcases hregime with hs | hall
    · exact Or.inl hs
    · exact Or.inr fun i => (hLcard i).trans (hall i)
  have hshiftEquiv :=
    ActiveProfileShiftedEquiv L k htotal hlabelRegime
  have hactiveMain :=
    hmain F (ActiveLabelFamily L k) hLcardActive r hr
  have hextremal :
      ProfileExtremal L r {h | h = k} =
        ProfileExtremal (ActiveLabelFamily L k) r
          {h | h = ActiveProfile k} := by
    have hp : ∀ {n} (x : Fin n → F),
        IsProfileUnion L {h | h = k} x ↔
          IsProfileUnion (ActiveLabelFamily L k)
            {h | h = ActiveProfile k} x := by
      intro n x
      simpa [IsProfileUnion] using ActiveProfileExactEquiv L k x
    unfold ProfileExtremal
    congr 1
    ext m
    constructor
    · rintro ⟨C, hrank, hprofile, rfl⟩
      refine ⟨C, hrank, ?_, rfl⟩
      intro x hx
      exact (hp x).mp (hprofile x hx)
    · rintro ⟨C, hrank, hprofile, rfl⟩
      refine ⟨C, hrank, ?_, rfl⟩
      intro x hx
      exact (hp x).mpr (hprofile x hx)
  have hformula (n : Nat) :
      ProfileMultinomial n (ActiveProfile k) *
            LabelProduct (ActiveLabelFamily L k) (ActiveProfile k) =
          ProfileMultinomial n k * LabelProduct L k := by
    rw [← ExactProfileCount, ← ExactProfileCount]
    congr 1
    ext x
    exact (ActiveProfileExactEquiv L k x).symm
  constructor
  · intro hshifted
    have hshiftedActive := hshiftEquiv.mp hshifted
    obtain ⟨hvalueActive, hrigidActive⟩ :=
      hactiveMain.1 hshiftedActive
    have hproductOriginal : LabelProduct L k = 1 := by
      rcases hshifted with ⟨ell, hlabels, hsum⟩
      unfold LabelProduct
      apply Finset.prod_eq_one
      intro i hi
      rw [hlabels i, Finset.card_singleton, one_pow]
    have hproductActive :
        LabelProduct (ActiveLabelFamily L k) (ActiveProfile k) = 1 := by
      rcases hshifted with ⟨ell, hlabels, hsum⟩
      unfold LabelProduct
      apply Finset.prod_eq_one
      intro j hj
      rw [show
          (ActiveLabelFamily L k).labels j =
            L.labels (ActiveProfileReindex k j).1 by rfl,
        hlabels (ActiveProfileReindex k j).1,
        Finset.card_singleton, one_pow]
    have hmultinomial :
        ProfileMultinomial (r + 1) (ActiveProfile k) =
          ProfileMultinomial (r + 1) k := by
      simpa [hproductActive, hproductOriginal] using hformula (r + 1)
    constructor
    · calc
        ProfileExtremal L r {h | h = k} =
            ProfileExtremal (ActiveLabelFamily L k) r
              {h | h = ActiveProfile k} := hextremal
        _ = ProfileMultinomial (r + 1) (ActiveProfile k) :=
          hvalueActive
        _ = ProfileMultinomial (r + 1) k := hmultinomial
    · intro C hrank hprofile hcard
      apply hrigidActive C hrank
      · intro x hx
        exact (ActiveProfileExactEquiv L k x).mp (hprofile x hx)
      · exact hcard.trans hextremal
  · intro hnotShifted
    have hnotShiftedActive :
        ¬ IsShiftedProfile (ActiveLabelFamily L k) (ActiveProfile k) :=
      fun h => hnotShifted (hshiftEquiv.mpr h)
    obtain ⟨hvalueActive, hrigidActive⟩ :=
      hactiveMain.2 hnotShiftedActive
    constructor
    · calc
        ProfileExtremal L r {h | h = k} =
            ProfileExtremal (ActiveLabelFamily L k) r
              {h | h = ActiveProfile k} := hextremal
        _ = ProfileMultinomial r (ActiveProfile k) *
              LabelProduct (ActiveLabelFamily L k) (ActiveProfile k) :=
          hvalueActive
        _ = ProfileMultinomial r k * LabelProduct L k := hformula r
    · intro C hrank hprofile hcard
      apply hrigidActive C hrank
      · intro x hx
        exact (ActiveProfileExactEquiv L k x).mp (hprofile x hx)
      · exact hcard.trans hextremal
