import Tablet.AffineProfileExtremal
import Tablet.AffineRankSandwich
import Tablet.AttainableCardinalities
import Tablet.CIdealBound
import Tablet.CoordinateRestriction
import Tablet.ExactProfileCardinalityLe
import Tablet.ExactProfileCount
import Tablet.IsProfile
import Tablet.LabelFamily
import Tablet.LengthMonotonicity
import Tablet.ProfileBoxSum
import Tablet.ProfileExtremal
import Tablet.ProfileProjection

-- [TABLET NODE: ExactProfileExtremalSandwich]
theorem ExactProfileExtremalSandwich {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (r : Nat) (k : Fin s → Nat) :
    AffineProfileExtremal L r {h | h = k} ≤
        ProfileExtremal L r {h | h = k} ∧
      ProfileExtremal L r {h | h = k} ≤
        AffineProfileExtremal L (r + 1) {h | h = k} := by
-- BODY
  classical
  let linearExact (t : Nat) :=
    AttainableCardinalities (LinearRank (F := F))
      (fun _ x => IsProfileUnion L {h | h = k} x) t
  let affineExact (t : Nat) :=
    AttainableCardinalities (AffineRank (F := F))
      (fun _ x => IsProfileUnion L {h | h = k} x) t
  have linear_nonempty (t : Nat) : (linearExact t).Nonempty := by
    refine ⟨0, ?_⟩
    let C : VectorFamily F :=
      { rowCount := 0
        columns := ∅ }
    refine ⟨C, ?_, ?_, rfl⟩
    · simp [C, LinearRank]
    · simp [C]
  have affine_nonempty (t : Nat) : (affineExact t).Nonempty := by
    refine ⟨0, ?_⟩
    let C : VectorFamily F :=
      { rowCount := 0
        columns := ∅ }
    refine ⟨C, ?_, ?_, rfl⟩
    · dsimp [C, AffineRank]
      rw [Finset.coe_empty, Set.image_empty, Submodule.span_empty]
      simp
    · simp [C]
  have linear_bdd (t : Nat) : BddAbove (linearExact t) := by
    refine ⟨ProfileExtremal L t {h | h = k}, ?_⟩
    intro m hm
    rcases hm with ⟨C, hCrank, hCprofile, hCcard⟩
    rw [← hCcard]
    apply ExactProfileCardinalityLe L t k C hCrank
    intro x hx
    rcases hCprofile x hx with ⟨h, hh, hhx⟩
    change h = k at hh
    simpa [hh] using hhx
  have affine_bdd (t : Nat) : BddAbove (affineExact t) := by
    refine ⟨ProfileExtremal L t {h | h = k}, ?_⟩
    intro m hm
    rcases hm with ⟨C, hCrank, hCprofile, hCcard⟩
    rw [← hCcard]
    apply ExactProfileCardinalityLe L t k C
      ((AffineRankSandwich C).1.trans hCrank)
    intro x hx
    rcases hCprofile x hx with ⟨h, hh, hhx⟩
    change h = k at hh
    simpa [hh] using hhx
  have affine_subset_linear (t : Nat) :
      affineExact t ⊆ linearExact t := by
    intro m hm
    rcases hm with ⟨C, hCrank, hCprofile, hCcard⟩
    exact ⟨C, (AffineRankSandwich C).1.trans hCrank,
      hCprofile, hCcard⟩
  have linear_subset_affine (t : Nat) :
      linearExact t ⊆ affineExact (t + 1) := by
    intro m hm
    rcases hm with ⟨C, hCrank, hCprofile, hCcard⟩
    refine ⟨C, ?_, hCprofile, hCcard⟩
    exact (AffineRankSandwich C).2.trans
      (Nat.add_le_add_right hCrank 1)
  constructor
  · change sSup (affineExact r) ≤ sSup (linearExact r)
    exact csSup_le_csSup (linear_bdd r) (affine_nonempty r)
      (affine_subset_linear r)
  · change sSup (linearExact r) ≤ sSup (affineExact (r + 1))
    exact csSup_le_csSup (affine_bdd (r + 1)) (linear_nonempty r)
      (linear_subset_affine r)
