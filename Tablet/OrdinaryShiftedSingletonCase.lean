import Tablet.AffineRankSandwich
import Tablet.AffineProfileExtremal
import Tablet.AttainableCardinalities
import Tablet.ExactProfileCardinalityLe
import Tablet.ExactProfileExtremalSandwich
import Tablet.FullProfileConstruction
import Tablet.IsProfile
import Tablet.IsProfileUnion
import Tablet.IsShiftedProfile
import Tablet.LabelProduct
import Tablet.ProfileExtremal
import Tablet.ShiftedFullProfileRankBound
import Tablet.SupportRows
import Tablet.TEven

-- [TABLET NODE: OrdinaryShiftedSingletonCase]
theorem OrdinaryShiftedSingletonCase {s : Nat}
    (k labelCard : Fin s → Nat) (hs : 0 < s)
    (hk : ∀ i, 0 < k i) (hlabelCard : ∀ i, 0 < labelCard i) :
    ∃ Q : Nat, 1 ≤ Q ∧
      ∀ (F : Type) [inst : Field F] (L : LabelFamily F s),
        (∀ i, (L.labels i).card = labelCard i) →
        IsShiftedProfile L k →
        ∀ r, Q ≤ r →
          ProfileExtremal L r {h | h = k} =
              ProfileMultinomial (r + 1) k ∧
            ∀ C : VectorFamily F,
              LinearRank C ≤ r →
              (∀ x ∈ C.columns, IsProfile L k x) →
              C.columns.card =
                  ProfileExtremal L r {h | h = k} →
              (SupportRows C).card = r + 1 := by
-- BODY
  classical
  obtain ⟨Q, hQ, hQspec⟩ := TEven k labelCard hs hlabelCard
  refine ⟨Q, hQ, ?_⟩
  intro F inst L hcards hshifted r hr
  have hfullRank :
      LinearRank (FullProfileFamily L (r + 1) k) ≤ r :=
    (ShiftedFullProfileRankBound L r k hshifted).2
  obtain ⟨ell, hlabels, _⟩ := hshifted
  have hsingleCard : ∀ i, labelCard i = 1 := by
    intro i
    calc
      labelCard i = (L.labels i).card := (hcards i).symm
      _ = 1 := by simp [hlabels i]
  have heven :=
    hQspec F L hcards (Or.inr hsingleCard) (r + 1) (by omega)
  obtain ⟨haffine, hrigid⟩ := heven.2.2 hsingleCard
  have hlabelProduct : LabelProduct L k = 1 := by
    simp [LabelProduct, hlabels]
  have hfullCard :
      (FullProfileFamily L (r + 1) k).columns.card =
        ProfileMultinomial (r + 1) k := by
    simpa [hlabelProduct] using
      (FullProfileConstruction L (r + 1) k).1
  have hfullProfile :
      ∀ x ∈ (FullProfileFamily L (r + 1) k).columns,
        IsProfile L k x := by
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have hlower :
      ProfileMultinomial (r + 1) k ≤
        ProfileExtremal L r {h | h = k} := by
    calc
      ProfileMultinomial (r + 1) k =
          (FullProfileFamily L (r + 1) k).columns.card :=
        hfullCard.symm
      _ ≤ ProfileExtremal L r {h | h = k} :=
        ExactProfileCardinalityLe L r k
          (FullProfileFamily L (r + 1) k) hfullRank hfullProfile
  have hupper :
      ProfileExtremal L r {h | h = k} ≤
        ProfileMultinomial (r + 1) k := by
    calc
      ProfileExtremal L r {h | h = k} ≤
          AffineProfileExtremal L (r + 1) {h | h = k} :=
        (ExactProfileExtremalSandwich L r k).2
      _ = ProfileMultinomial (r + 1) k := haffine
  have hextremal :
      ProfileExtremal L r {h | h = k} =
        ProfileMultinomial (r + 1) k :=
    Nat.le_antisymm hupper hlower
  refine ⟨hextremal, ?_⟩
  intro C hCrank hCprofile hCcard
  have hCarank : AffineRank C ≤ r + 1 :=
    (AffineRankSandwich C).2.trans (Nat.add_le_add_right hCrank 1)
  have hCaffine :
      C.columns.card =
        AffineProfileExtremal L (r + 1) {h | h = k} := by
    calc
      C.columns.card = ProfileExtremal L r {h | h = k} := hCcard
      _ = ProfileMultinomial (r + 1) k := hextremal
      _ = AffineProfileExtremal L (r + 1) {h | h = k} := haffine.symm
  have hweight : 0 < ∑ i, k i := by
    let i : Fin s := ⟨0, hs⟩
    exact (hk i).trans_le
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i))
  exact hrigid C hCarank hCprofile hCaffine hweight
