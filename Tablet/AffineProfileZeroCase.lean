import Tablet.AffineProfileExtremal
import Tablet.AffineRank
import Tablet.AffineRankSandwich
import Tablet.AttainableCardinalities
import Tablet.CIdealBound
import Tablet.ExactProfileCardinalityLe
import Tablet.IsProfile
import Tablet.IsProfileUnion
import Tablet.ProfileBoxSum
import Tablet.ProfileExtremal

-- [TABLET NODE: AffineProfileZeroCase]
theorem AffineProfileZeroCase {F : Type} [Field F] {s : Nat}
    (hs : 0 < s) (L : LabelFamily F s) (k : Fin s → Nat)
    (hk : ∀ i, k i = 0) (r : Nat) (hr : 1 ≤ r) :
    AffineProfileExtremal L r {p | p = k} = 1 := by
-- BODY
  classical
  have hbox : ProfileBoxSum L r k = 1 := by
    rw [show k = 0 by funext i; simp [hk i]]
    have hIic :
        Finset.Iic (0 : Fin s → Nat) = {0} := by
      ext p
      simp only [Finset.mem_Iic, Finset.mem_singleton]
      constructor
      · intro hp
        funext i
        exact Nat.eq_zero_of_le_zero (hp i)
      · rintro rfl
        exact le_rfl
    unfold ProfileBoxSum
    rw [hIic]
    simp [ProfileMultinomial, LabelProduct, Nat.multinomial]
    exact Nat.div_self (Nat.factorial_pos r)
  let affineExact : Set Nat :=
    AttainableCardinalities (AffineRank (F := F))
      (fun _ x => IsProfileUnion L {p | p = k} x) r
  have hnonempty : affineExact.Nonempty := by
    refine ⟨0, ?_⟩
    let C : VectorFamily F := { rowCount := 0, columns := ∅ }
    refine ⟨C, ?_, ?_, rfl⟩
    · dsimp [C, AffineRank]
      rw [Finset.coe_empty, Set.image_empty, Submodule.span_empty]
      simp
    · simp [C]
  have hupper : ∀ q ∈ affineExact, q ≤ 1 := by
    intro q hq
    rcases hq with ⟨C, hCrank, hCprofile, hCcard⟩
    have hp : ∀ x ∈ C.columns, IsProfile L k x := by
      intro x hx
      rcases hCprofile x hx with ⟨p, hpEq, hpx⟩
      change p = k at hpEq
      simpa [hpEq] using hpx
    calc
      q = C.columns.card := hCcard.symm
      _ ≤ ProfileExtremal L r {p | p = k} :=
        ExactProfileCardinalityLe L r k C
          ((AffineRankSandwich C).1.trans hCrank) hp
      _ ≤ ProfileBoxSum L r k :=
        (CIdealBound (ZMod 2) hs L r 0 k).2.1
      _ = 1 := hbox
  have hbdd : BddAbove affineExact := ⟨1, hupper⟩
  let z : Fin 0 → F := fun i => Fin.elim0 i
  let C : VectorFamily F := { rowCount := 0, columns := {z} }
  have hCrank : AffineRank C = 1 := by
    unfold AffineRank
    dsimp [C]
    rw [Finset.coe_singleton, Set.image_singleton]
    exact finrank_span_singleton (by simp)
  have hzprofile : IsProfile L k z := by
    constructor
    · intro i
      simpa [z, hk i]
    · intro p
      exact Fin.elim0 p
  have hone_mem : 1 ∈ affineExact := by
    refine ⟨C, ?_, ?_, by simp [C]⟩
    · rw [hCrank]
      exact hr
    · intro x hx
      have hxz : x = z := by simpa [C] using hx
      subst x
      exact ⟨k, rfl, hzprofile⟩
  unfold AffineProfileExtremal
  change sSup affineExact = 1
  exact le_antisymm (csSup_le hnonempty hupper) (le_csSup hbdd hone_mem)
