import Tablet.AffineProfileExtremal
import Tablet.AffineRank
import Tablet.AttainableCardinalities
import Tablet.FullProfileConstruction
import Tablet.FullProfileFamily
import Tablet.IsProfile
import Tablet.IsProfileUnion
import Tablet.LabelProduct
import Tablet.ProfileMultinomial
import Tablet.SingletonWeightOneAffineGeometry
import Tablet.SupportRows

-- [TABLET NODE: AffineProfileWeightOneSingletonCase]
theorem AffineProfileWeightOneSingletonCase
    {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (k : Fin s → Nat)
    (hsum : ∑ i, k i = 1)
    (hsingle : ∀ i, (L.labels i).card = 1)
    (r : Nat) (hr : 1 ≤ r) :
    AffineProfileExtremal L r {h | h = k} = ProfileMultinomial r k ∧
      ∀ C : VectorFamily F,
        AffineRank C ≤ r →
        (∀ x ∈ C.columns, IsProfile L k x) →
        C.columns.card = AffineProfileExtremal L r {h | h = k} →
        (SupportRows C).card = r := by
-- BODY
  classical
  let affineExact : Set Nat :=
    AttainableCardinalities (AffineRank (F := F))
      (fun _ x => IsProfileUnion L {h | h = k} x) r
  have hnonempty : affineExact.Nonempty := by
    refine ⟨0, ?_⟩
    let C : VectorFamily F := { rowCount := 0, columns := ∅ }
    refine ⟨C, ?_, ?_, rfl⟩
    · dsimp [C, AffineRank]
      rw [Finset.coe_empty, Set.image_empty, Submodule.span_empty]
      simp
    · simp [C]
  have hupper : ∀ q ∈ affineExact, q ≤ r := by
    intro q hq
    rcases hq with ⟨C, hCrank, hCprofile, hCcard⟩
    have hp : ∀ x ∈ C.columns, IsProfile L k x := by
      intro x hx
      rcases hCprofile x hx with ⟨h, hh, hhx⟩
      change h = k at hh
      simpa [hh] using hhx
    rw [← hCcard]
    rw [← (SingletonWeightOneAffineGeometry L k C hsum hsingle hp).1]
    exact hCrank
  have hbdd : BddAbove affineExact := ⟨r, hupper⟩
  let D := FullProfileFamily L r k
  have hDsupport : (SupportRows D).card = r := by
    apply (FullProfileConstruction L r k).2.2.2
    exact ⟨by omega, by omega⟩
  have hDprofile : ∀ x ∈ D.columns, IsProfile L k x := by
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have hDcard : D.columns.card = r :=
    (SingletonWeightOneAffineGeometry L k D hsum hsingle hDprofile).2.trans
      hDsupport
  have hDrank : AffineRank D ≤ r := by
    rw [(SingletonWeightOneAffineGeometry L k D hsum hsingle hDprofile).1,
      hDcard]
  have hrmem : r ∈ affineExact := by
    refine ⟨D, hDrank, ?_, hDcard⟩
    intro x hx
    exact ⟨k, rfl, hDprofile x hx⟩
  have hext : AffineProfileExtremal L r {h | h = k} = r := by
    unfold AffineProfileExtremal
    change sSup affineExact = r
    apply le_antisymm
    · exact csSup_le hnonempty hupper
    · exact le_csSup hbdd hrmem
  have hlabelProduct : LabelProduct L k = 1 := by
    unfold LabelProduct
    apply Finset.prod_eq_one
    intro i hi
    rw [hsingle i]
    simp
  have hmulti : ProfileMultinomial r k = r := by
    have hcount := (FullProfileConstruction L r k).1
    rw [hDcard] at hcount
    simpa [D, hlabelProduct] using hcount.symm
  constructor
  · rw [hext, hmulti]
  · intro C hCrank hCprofile hCcard
    have hgeom :=
      SingletonWeightOneAffineGeometry L k C hsum hsingle hCprofile
    calc
      (SupportRows C).card = C.columns.card := hgeom.2.symm
      _ = AffineProfileExtremal L r {h | h = k} := hCcard
      _ = r := hext
