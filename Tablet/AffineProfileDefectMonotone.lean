import Tablet.AffineProfileExtremal
import Tablet.AffineRankSandwich
import Tablet.AttainableCardinalities
import Tablet.CIdealBound
import Tablet.ExactProfileCardinalityLe
import Tablet.AffineProfileShift
import Tablet.FullProfileConstruction
import Tablet.FullProfileFamily
import Tablet.IsProfileUnion
import Tablet.LabelFamily
import Tablet.ProfileBaseCount
import Tablet.ProfileCountPascal
import Tablet.ProfileDecrement
import Tablet.ShiftedAffineSliceRecurrence

-- [TABLET NODE: AffineProfileDefectMonotone]
theorem AffineProfileDefectMonotone {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (k : Fin s → Nat) (r : Nat)
    (hs : 0 < s)
    (hregime : s = 1 ∨ ∀ i, (L.labels i).card = 1)
    (hweight : 2 ≤ ∑ i, k i)
    (hr : (∑ i, k i) + 1 ≤ r)
    (hsmaller : ∀ i, 0 < k i →
      AffineProfileExtremal L (r - 1 + AffineProfileShift L)
          {k' | k' = ProfileDecrement k i} =
        ProfileBaseCount L (r - 1) (ProfileDecrement k i)) :
    ProfileBaseCount L r k ≤
        AffineProfileExtremal L (r + AffineProfileShift L) {k' | k' = k} ∧
      ProfileBaseCount L (r - 1) k ≤
        AffineProfileExtremal L (r - 1 + AffineProfileShift L)
          {k' | k' = k} ∧
      AffineProfileExtremal L (r + AffineProfileShift L) {k' | k' = k} -
          ProfileBaseCount L r k ≤
        AffineProfileExtremal L (r - 1 + AffineProfileShift L)
            {k' | k' = k} -
          ProfileBaseCount L (r - 1) k := by
-- BODY
  classical
  let affineExact (t : Nat) (profile : Fin s → Nat) : Set Nat :=
    AttainableCardinalities (AffineRank (F := F))
      (fun _ x => IsProfileUnion L {h | h = profile} x) t
  have affine_bdd (t : Nat) (profile : Fin s → Nat) :
      BddAbove (affineExact t profile) := by
    refine ⟨ProfileBoxSum L t profile, ?_⟩
    intro q hq
    rcases hq with ⟨C, hCrank, hCprofile, hCcard⟩
    have hprofile : ∀ x ∈ C.columns, IsProfile L profile x := by
      intro x hx
      rcases hCprofile x hx with ⟨h, hh, hhx⟩
      change h = profile at hh
      simpa [hh] using hhx
    calc
      q = C.columns.card := hCcard.symm
      _ ≤ ProfileExtremal L t {h | h = profile} :=
        ExactProfileCardinalityLe L t profile C
          ((AffineRankSandwich C).1.trans hCrank) hprofile
      _ ≤ ProfileBoxSum L t profile :=
        (CIdealBound (ZMod 2) hs L t 0 profile).2.1
  have affine_mem_le (t : Nat) (profile : Fin s → Nat)
      (q : Nat) (hq : q ∈ affineExact t profile) :
      q ≤ AffineProfileExtremal L t {h | h = profile} := by
    unfold AffineProfileExtremal
    exact le_csSup (affine_bdd t profile) hq
  have lower_bound (n : Nat) (hnpos : 0 < n) :
      ProfileBaseCount L n k ≤
        AffineProfileExtremal L (n + AffineProfileShift L)
          {h | h = k} := by
    let Dfull := FullProfileFamily L n k
    have hfullrank :
        AffineRank Dfull ≤ n + AffineProfileShift L := by
      by_cases hshift :
          s = 1 ∧ ∃ i, 1 < (L.labels i).card
      · have hrank :=
          (FullProfileConstruction L n k).2.2.1 hshift
        simpa [Dfull, AffineProfileShift, hshift] using hrank
      · have hsingle : ∀ i, (L.labels i).card = 1 := by
          rcases hregime with hsone | hsingle
          · intro i
            have hpos : 0 < (L.labels i).card :=
              Finset.card_pos.mpr (L.nonempty i)
            by_contra hne
            have hlarge : 1 < (L.labels i).card := by omega
            exact hshift ⟨hsone, ⟨i, hlarge⟩⟩
          · exact hsingle
        have hrank :=
          (FullProfileConstruction L n k).2.1 ⟨hnpos, hsingle⟩
        simpa [Dfull, AffineProfileShift, hshift] using hrank
    apply affine_mem_le
      (n + AffineProfileShift L) k (ProfileBaseCount L n k)
    refine ⟨Dfull, hfullrank, ?_, ?_⟩
    · intro z hz
      refine ⟨k, rfl, ?_⟩
      change z ∈
        (Fintype.piFinset fun _ : Fin n =>
          insert 0 (Finset.univ.biUnion fun i => L.labels i)).filter
            (fun z => IsProfile L k z) at hz
      exact (Finset.mem_filter.mp hz).2
    · simpa [Dfull, ProfileBaseCount] using
        (FullProfileConstruction L n k).1
  have hrpos : 0 < r := by omega
  have hrpredpos : 0 < r - 1 := by omega
  have hlower_r := lower_bound r hrpos
  have hlower_pred := lower_bound (r - 1) hrpredpos
  let S : Nat :=
    ∑ i ∈ Finset.univ.filter (fun i => 0 < k i),
      (L.labels i).card *
        ProfileBaseCount L (r - 1) (ProfileDecrement k i)
  have hrec :
      AffineProfileExtremal L (r + AffineProfileShift L) {h | h = k} ≤
        AffineProfileExtremal L (r - 1 + AffineProfileShift L)
            {h | h = k} + S := by
    calc
      AffineProfileExtremal L (r + AffineProfileShift L) {h | h = k} ≤
          AffineProfileExtremal L (r - 1 + AffineProfileShift L)
              {h | h = k} +
            ∑ i ∈ Finset.univ.filter (fun i => 0 < k i),
              (L.labels i).card *
                AffineProfileExtremal L
                  (r - 1 + AffineProfileShift L)
                  {h | h = ProfileDecrement k i} :=
        ShiftedAffineSliceRecurrence L k r hs hregime hweight hr
      _ = AffineProfileExtremal L (r - 1 + AffineProfileShift L)
              {h | h = k} + S := by
        dsimp [S]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        have hset :
            ({ProfileDecrement k i} : Set (Fin s → Nat)) =
              {h | h = ProfileDecrement k i} := by
          ext h
          simp
        rw [hset, hsmaller i (Finset.mem_filter.mp hi).2]
  have hrpredsucc : r - 1 + 1 = r := by omega
  have hpascal :
      ProfileBaseCount L r k =
        ProfileBaseCount L (r - 1) k + S := by
    simpa only [ProfileBaseCount, hrpredsucc, S] using
      (ProfileCountPascal (n := r - 1) L k)
  refine ⟨hlower_r, hlower_pred, ?_⟩
  omega
