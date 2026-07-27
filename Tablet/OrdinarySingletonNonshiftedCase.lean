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
  sorry
