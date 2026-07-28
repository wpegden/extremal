import Tablet.AffineProfileExtremal
import Tablet.AttainableCardinalities
import Tablet.IsProfile
import Tablet.IsProfileUnion
import Tablet.LabelProduct
import Tablet.ProfileExtremal
import Tablet.SingletonProfileRankEquality
import Tablet.SupportRows
import Tablet.TEven

-- [TABLET NODE: OrdinarySingletonNonshiftedCase]
theorem OrdinarySingletonNonshiftedCase {s : Nat}
    (k labelCard : Fin s → Nat) (hs : 0 < s)
    (hk : ∀ i, 0 < k i) (hlabelCard : ∀ i, 0 < labelCard i) :
    ∃ Q : Nat, 1 ≤ Q ∧
      ∀ (F : Type) [inst : Field F] (L : LabelFamily F s),
        (∀ i, (L.labels i).card = labelCard i) →
        (∀ i, labelCard i = 1) →
        ∀ ell : Fin s → F,
          (∀ i, L.labels i = {ell i}) →
          (∑ i, (k i : F) * ell i ≠ 0) →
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
  intro F inst L hcards hsingleCard ell hlabels hweight r hr
  have heven :=
    hQspec F L hcards (Or.inr hsingleCard) r hr
  obtain ⟨haffine, hrigid⟩ := heven.2.2 hsingleCard
  have hattainable :
      AttainableCardinalities (LinearRank (F := F))
          (fun _ x => IsProfileUnion L {h | h = k} x) r =
        AttainableCardinalities (AffineRank (F := F))
          (fun _ x => IsProfileUnion L {h | h = k} x) r := by
    ext m
    constructor
    · rintro ⟨C, hCrank, hCunion, hCcard⟩
      have hCprofile :
          ∀ x ∈ C.columns, IsProfile L k x := by
        intro x hx
        rcases hCunion x hx with ⟨h, hhk, hhx⟩
        change h = k at hhk
        simpa [hhk] using hhx
      have hrank :=
        SingletonProfileRankEquality L k ell C hlabels hweight hCprofile
      refine ⟨C, ?_, hCunion, hCcard⟩
      rwa [hrank]
    · rintro ⟨C, hCrank, hCunion, hCcard⟩
      have hCprofile :
          ∀ x ∈ C.columns, IsProfile L k x := by
        intro x hx
        rcases hCunion x hx with ⟨h, hhk, hhx⟩
        change h = k at hhk
        simpa [hhk] using hhx
      have hrank :=
        SingletonProfileRankEquality L k ell C hlabels hweight hCprofile
      refine ⟨C, ?_, hCunion, hCcard⟩
      rwa [← hrank]
  have hextremal :
      ProfileExtremal L r {h | h = k} =
        AffineProfileExtremal L r {h | h = k} := by
    unfold ProfileExtremal AffineProfileExtremal
    rw [hattainable]
  have hlabelProduct : LabelProduct L k = 1 := by
    simp [LabelProduct, hlabels]
  refine ⟨?_, ?_⟩
  · calc
      ProfileExtremal L r {h | h = k} =
          AffineProfileExtremal L r {h | h = k} := hextremal
      _ = ProfileMultinomial r k := haffine
      _ = ProfileMultinomial r k * LabelProduct L k := by
        simp [hlabelProduct]
  · intro C hCrank hCprofile hCcard
    have hrank :=
      SingletonProfileRankEquality L k ell C hlabels hweight hCprofile
    have hCarank : AffineRank C ≤ r := by
      rwa [hrank]
    have hCaffine :
        C.columns.card =
          AffineProfileExtremal L r {h | h = k} :=
      hCcard.trans hextremal
    have hpositive : 0 < ∑ i, k i := by
      let i : Fin s := ⟨0, hs⟩
      exact (hk i).trans_le
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i))
    exact hrigid C hCarank hCprofile hCaffine hpositive
