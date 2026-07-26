import Tablet.CKZero
import Tablet.TCoNonzero
import Tablet.CoWeightLayerSize

-- [TABLET NODE: TCo]
theorem TCo
    (F : Type) [Field F] [Fintype F]
    (hq : Fintype.card F ≠ 2) (k : Nat) :
    ∃ R : Nat, ∀ r : Nat, R ≤ r →
      CoWeightExtremal F r {i | i = k} =
        CoWeightLayerSize (Fintype.card F) r k := by
-- BODY
  by_cases hk : k = 0
  · subst k
    refine ⟨0, fun r _ => ?_⟩
    simpa [CoWeightLayerSize] using (CKZero F r).1
  · let q := Fintype.card F
    let R := max (3 * q ^ 2 * k) (q * k ^ 3)
    refine ⟨R, fun r hr => ?_⟩
    have hkpos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    have hlinear : 3 * q ^ 2 * k ≤ r :=
      (Nat.le_max_left _ _).trans hr
    have hbase : q * k ^ 3 ≤ r :=
      (Nat.le_max_right _ _).trans hr
    have hqpos : 0 < q := Fintype.card_pos
    have hbasepos : 0 < q * k ^ 3 := by positivity
    have hrpos : 0 < r := hbasepos.trans_le hbase
    have hrle : r ≤ r ^ 2 := by nlinarith
    have hquadratic : q * k ^ 3 ≤ r ^ 2 := hbase.trans hrle
    exact (TCoNonzero F r k hq hkpos hlinear hquadratic).1
