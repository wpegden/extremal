import Tablet.AffineProfileExtremal
import Tablet.AffineRankSandwich
import Tablet.AttainableCardinalities
import Tablet.ExactProfileCardinalityLe
import Tablet.ExactProfileExtremalSandwich
import Tablet.FullProfileConstruction
import Tablet.IsProfile
import Tablet.IsProfileUnion
import Tablet.LabelProduct
import Tablet.ProfileMultinomial
import Tablet.ProfileExtremal
import Tablet.SupportRows
import Tablet.TEven

-- [TABLET NODE: OrdinaryOneListNonsingletonCase]
theorem OrdinaryOneListNonsingletonCase {s : Nat}
    (k labelCard : Fin s → Nat) (hs : 0 < s)
    (hk : ∀ i, 0 < k i) (hlabelCard : ∀ i, 0 < labelCard i) :
    ∃ Q : Nat, 1 ≤ Q ∧
      ∀ (F : Type) [inst : Field F] (L : LabelFamily F s),
        (∀ i, (L.labels i).card = labelCard i) →
        s = 1 →
        (∃ i, 1 < labelCard i) →
        ∀ r, Q ≤ r →
          ProfileExtremal L r {h | h = k} =
              ProfileMultinomial r k * LabelProduct L k ∧
            ∀ C : VectorFamily F,
              LinearRank C ≤ r →
              (∀ x ∈ C.columns, IsProfile L k x) →
              C.columns.card =
                  ProfileExtremal L r {h | h = k} →
              (SupportRows C).card = r := by
-- BODY
  classical
  obtain ⟨Q, hQ, hQspec⟩ := TEven k labelCard hs hlabelCard
  refine ⟨Q, hQ, ?_⟩
  intro F inst L hcards hsone hnonsingle r hr
  have hrSucc : Q ≤ r + 1 := hr.trans (Nat.le_add_right r 1)
  have heven :=
    hQspec F L hcards (Or.inl hsone) (r + 1) hrSucc
  have hone := heven.2.1 ⟨hsone, hnonsingle⟩
  have haffine :
      AffineProfileExtremal L (r + 1) {h | h = k} =
        ProfileMultinomial r k * LabelProduct L k := by
    simpa using hone.1
  have hfullProfile :
      ∀ x ∈ (FullProfileFamily L r k).columns, IsProfile L k x := by
    intro x hx
    change x ∈
      (Fintype.piFinset fun _ : Fin r =>
        insert 0 (Finset.univ.biUnion fun i => L.labels i)).filter
          (fun x => IsProfile L k x) at hx
    exact (Finset.mem_filter.mp hx).2
  have hfullRank :
      LinearRank (FullProfileFamily L r k) ≤ r := by
    unfold LinearRank
    simpa using
      (Submodule.finrank_le
        (Submodule.span F
          ((FullProfileFamily L r k).columns :
            Set (Fin (FullProfileFamily L r k).rowCount → F))))
  have hlower :
      ProfileMultinomial r k * LabelProduct L k ≤
        ProfileExtremal L r {h | h = k} := by
    rw [← (FullProfileConstruction L r k).1]
    exact
      ExactProfileCardinalityLe L r k (FullProfileFamily L r k)
        hfullRank hfullProfile
  have hupper :
      ProfileExtremal L r {h | h = k} ≤
        ProfileMultinomial r k * LabelProduct L k :=
    (ExactProfileExtremalSandwich L r k).2.trans_eq haffine
  have hordinary :
      ProfileExtremal L r {h | h = k} =
        ProfileMultinomial r k * LabelProduct L k :=
    Nat.le_antisymm hupper hlower
  refine ⟨hordinary, ?_⟩
  intro C hCrank hCprofile hCcard
  have hAffineRank : AffineRank C ≤ r + 1 :=
    (AffineRankSandwich C).2.trans (Nat.add_le_add_right hCrank 1)
  have hCaffine :
      C.columns.card =
        AffineProfileExtremal L (r + 1) {h | h = k} := by
    calc
      C.columns.card = ProfileExtremal L r {h | h = k} := hCcard
      _ = ProfileMultinomial r k * LabelProduct L k := hordinary
      _ = AffineProfileExtremal L (r + 1) {h | h = k} := haffine.symm
  have hweight : 0 < ∑ i, k i := by
    let i : Fin s := ⟨0, hs⟩
    have hi :
        k i ≤ ∑ j, k j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact (hk i).trans_le hi
  simpa using hone.2 C hAffineRank hCprofile hCaffine hweight
