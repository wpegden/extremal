import Tablet.AffineProfileDefectMonotone
import Tablet.AffineProfileWeightOneOneListCase
import Tablet.AffineProfileWeightOneSingletonCase
import Tablet.AffineProfileZeroCase
import Tablet.AffineProfileStrictEquality
import Tablet.AffineProfileExtremal
import Tablet.AffineProfileShift
import Tablet.AffineRank
import Tablet.AffineRankPivot
import Tablet.AffineRankSandwich
import Tablet.CIdealBound
import Tablet.EventuallyZeroOfStrictDescent
import Tablet.FullProfileConstruction
import Tablet.IsProfile
import Tablet.IsProfileUnion
import Tablet.LabelFamily
import Tablet.LabelProduct
import Tablet.ProfileBaseCount
import Tablet.ProfileCountPascal
import Tablet.ProfileDecrement
import Tablet.ProfileMultinomial
import Tablet.ShiftedAffineSliceRecurrence
import Tablet.SupportRows

-- [TABLET NODE: TEven]
theorem TEven {s : Nat} (k labelCard : Fin s → Nat) (hs : 0 < s)
    (hlabelCard : ∀ i, 0 < labelCard i) :
    ∃ Q : Nat, 1 ≤ Q ∧
      ∀ (F : Type) [inst : Field F] (L : LabelFamily F s),
        (∀ i, (L.labels i).card = labelCard i) →
        (s = 1 ∨ ∀ i, labelCard i = 1) →
        ∀ r, Q ≤ r →
          ((∀ i, k i = 0) →
            AffineProfileExtremal L r {k' | k' = k} = 1) ∧
          ((s = 1 ∧ ∃ i, 1 < labelCard i) →
            AffineProfileExtremal L r {k' | k' = k} =
                ProfileMultinomial (r - 1) k * LabelProduct L k ∧
              ∀ C : VectorFamily F,
                AffineRank C ≤ r →
                (∀ x ∈ C.columns, IsProfile L k x) →
                C.columns.card =
                    AffineProfileExtremal L r {k' | k' = k} →
                0 < ∑ i, k i →
                (SupportRows C).card = r - 1) ∧
          ((∀ i, labelCard i = 1) →
            AffineProfileExtremal L r {k' | k' = k} =
                ProfileMultinomial r k ∧
              ∀ C : VectorFamily F,
                AffineRank C ≤ r →
                (∀ x ∈ C.columns, IsProfile L k x) →
                C.columns.card =
                    AffineProfileExtremal L r {k' | k' = k} →
                0 < ∑ i, k i →
                (SupportRows C).card = r) := by
-- BODY
  classical
  induction hsum : ∑ i, k i using Nat.strong_induction_on generalizing k with
  | h m ih =>
    have decrement_sum (i : Fin s) (hi : 0 < k i) :
        ∑ j, ProfileDecrement k i j = m - 1 := by
      have hdec :=
        Finset.sum_update_of_mem (Finset.mem_univ i) k (k i - 1)
      have horig :=
        Finset.sum_update_of_mem (Finset.mem_univ i) k (k i)
      rw [Function.update_eq_self] at horig
      change (∑ j, Function.update k i (k i - 1) j) = _
      rw [hdec]
      rw [horig] at hsum
      omega
    by_cases hm0 : m = 0
    · refine ⟨1, by simp, ?_⟩
      intro F inst L hcards hregime r hr
      have hkzero : ∀ i, k i = 0 := by
        intro i
        have hle : k i ≤ ∑ j, k j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ i)
        omega
      have hext := AffineProfileZeroCase hs L k hkzero r hr
      have hmultiZero (n : Nat) : ProfileMultinomial n k = 1 := by
        simp [ProfileMultinomial, hkzero, Nat.multinomial]
        exact Nat.div_self (Nat.factorial_pos n)
      have hproductZero : LabelProduct L k = 1 := by
        simp [LabelProduct, hkzero]
      refine ⟨fun _ => hext, ?_, ?_⟩
      · intro _
        constructor
        · rw [hext, hmultiZero, hproductZero]
        · intro C hCrank hCprofile hCcard hpos
          omega
      · intro _
        constructor
        · rw [hext, hmultiZero]
        · intro C hCrank hCprofile hCcard hpos
          omega
    by_cases hm1 : m = 1
    · refine ⟨3, by omega, ?_⟩
      intro F inst L hcards hregime r hr
      have hsum1 : ∑ i, k i = 1 := by omega
      refine ⟨?_, ?_, ?_⟩
      · intro hkzero
        have : (∑ i, k i) = 0 := by simp [hkzero]
        omega
      · intro hlargeCard
        rcases hlargeCard with ⟨hsone, i, hi⟩
        subst s
        have hi0 : i = 0 := Fin.eq_zero i
        subst i
        have hlargeL : 1 < (L.labels 0).card := by
          simpa [hcards 0] using hi
        have hcase :=
          AffineProfileWeightOneOneListCase L k hsum1 r hr hlargeL
        refine ⟨hcase.1, ?_⟩
        intro C hCrank hCprofile hCcard hpos
        exact hcase.2 C hCrank hCprofile hCcard
      · intro hsingleCard
        have hsingleL : ∀ i, (L.labels i).card = 1 :=
          fun i => (hcards i).trans (hsingleCard i)
        have hcase :=
          AffineProfileWeightOneSingletonCase L k hsum1 hsingleL r
            (by omega)
        refine ⟨hcase.1, ?_⟩
        intro C hCrank hCprofile hCcard hpos
        exact hcase.2 C hCrank hCprofile hCcard
    have hm2 : 2 ≤ m := by omega
    have dec_lt (i : Fin s) (hi : 0 < k i) :
        m - 1 < m := by omega
    have dec_result (i : Fin s) (hi : 0 < k i) :=
      ih (m - 1) (dec_lt i hi) (ProfileDecrement k i)
        (decrement_sum i hi)
    let decQ : Fin s → Nat :=
      fun i => if hi : 0 < k i then Classical.choose (dec_result i hi) else 1
    have decQ_spec (i : Fin s) (hi : 0 < k i) :
        1 ≤ decQ i ∧
          ∀ (F : Type) [Field F] (L : LabelFamily F s),
            (∀ j, (L.labels j).card = labelCard j) →
            (s = 1 ∨ ∀ j, labelCard j = 1) →
            ∀ r, decQ i ≤ r →
              ((∀ j, ProfileDecrement k i j = 0) →
                AffineProfileExtremal L r
                    {k' | k' = ProfileDecrement k i} = 1) ∧
              ((s = 1 ∧ ∃ j, 1 < labelCard j) →
                AffineProfileExtremal L r
                    {k' | k' = ProfileDecrement k i} =
                      ProfileMultinomial (r - 1) (ProfileDecrement k i) *
                        LabelProduct L (ProfileDecrement k i) ∧
                  ∀ C : VectorFamily F,
                    AffineRank C ≤ r →
                    (∀ x ∈ C.columns,
                      IsProfile L (ProfileDecrement k i) x) →
                    C.columns.card =
                      AffineProfileExtremal L r
                        {k' | k' = ProfileDecrement k i} →
                    0 < ∑ j, ProfileDecrement k i j →
                    (SupportRows C).card = r - 1) ∧
              ((∀ j, labelCard j = 1) →
                AffineProfileExtremal L r
                    {k' | k' = ProfileDecrement k i} =
                      ProfileMultinomial r (ProfileDecrement k i) ∧
                  ∀ C : VectorFamily F,
                    AffineRank C ≤ r →
                    (∀ x ∈ C.columns,
                      IsProfile L (ProfileDecrement k i) x) →
                    C.columns.card =
                      AffineProfileExtremal L r
                        {k' | k' = ProfileDecrement k i} →
                    0 < ∑ j, ProfileDecrement k i j →
                    (SupportRows C).card = r) := by
      dsimp [decQ]
      rw [dif_pos hi]
      simpa only [Set.setOf_eq_eq_singleton, decrement_sum i hi] using
        (Classical.choose_spec (dec_result i hi))
    let Q0 : Nat := 2 * m + 3 + ∑ i, decQ i
    have hQ0one : 1 ≤ Q0 := by
      dsimp [Q0]
      omega
    have hQ0weight : 2 * m + 3 ≤ Q0 := by
      dsimp [Q0]
      omega
    have hQ0dec (i : Fin s) : decQ i + 2 ≤ Q0 := by
      have hle : decQ i ≤ ∑ j, decQ j := by
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      dsimp [Q0]
      omega
    let H : Nat :=
      ∑ p ∈ Finset.Iic k,
        (ProfileMultinomial Q0 p + ProfileMultinomial (Q0 + 1) p) *
          ∏ i, labelCard i ^ p i
    let Qstar : Nat := Q0 + H + 1
    refine ⟨Qstar + 2, by omega, ?_⟩
    intro F inst L hcards hregimeCard r hr
    have hregimeL :
        s = 1 ∨ ∀ i, (L.labels i).card = 1 := by
      rcases hregimeCard with hsone | hsingle
      · exact Or.inl hsone
      · exact Or.inr fun i => (hcards i).trans (hsingle i)
    have finish
        (hshiftle : AffineProfileShift L ≤ 1)
        (hsmall : ∀ i, 0 < k i → ∀ t, decQ i ≤ t →
          AffineProfileExtremal L (t + AffineProfileShift L)
                {p | p = ProfileDecrement k i} =
              ProfileBaseCount L t (ProfileDecrement k i) ∧
            ∀ D : VectorFamily F,
              AffineRank D ≤ t + AffineProfileShift L →
              (∀ x ∈ D.columns, IsProfile L (ProfileDecrement k i) x) →
              D.columns.card =
                ProfileBaseCount L t (ProfileDecrement k i) →
              (SupportRows D).card = t) :
        ((∀ i, k i = 0) →
            AffineProfileExtremal L r {k' | k' = k} = 1) ∧
          ((s = 1 ∧ ∃ i, 1 < labelCard i) →
            AffineProfileExtremal L r {k' | k' = k} =
                ProfileMultinomial (r - 1) k * LabelProduct L k ∧
              ∀ C : VectorFamily F,
                AffineRank C ≤ r →
                (∀ x ∈ C.columns, IsProfile L k x) →
                C.columns.card =
                    AffineProfileExtremal L r {k' | k' = k} →
                0 < ∑ i, k i →
                (SupportRows C).card = r - 1) ∧
          ((∀ i, labelCard i = 1) →
            AffineProfileExtremal L r {k' | k' = k} =
                ProfileMultinomial r k ∧
              ∀ C : VectorFamily F,
                AffineRank C ≤ r →
                (∀ x ∈ C.columns, IsProfile L k x) →
                C.columns.card =
                    AffineProfileExtremal L r {k' | k' = k} →
                0 < ∑ i, k i →
                (SupportRows C).card = r) := by
      let affineExact (budget : Nat) (profile : Fin s → Nat) : Set Nat :=
        AttainableCardinalities (AffineRank (F := F))
          (fun _ x => IsProfileUnion L {p | p = profile} x) budget
      have affine_nonempty (budget : Nat) (profile : Fin s → Nat) :
          (affineExact budget profile).Nonempty := by
        refine ⟨0, ?_⟩
        let C : VectorFamily F := { rowCount := 0, columns := ∅ }
        refine ⟨C, ?_, ?_, rfl⟩
        · dsimp [C, AffineRank]
          rw [Finset.coe_empty, Set.image_empty, Submodule.span_empty]
          simp
        · simp [C]
      have affine_upper (budget : Nat) (profile : Fin s → Nat) :
          AffineProfileExtremal L budget {p | p = profile} ≤
            ProfileBoxSum L budget profile := by
        unfold AffineProfileExtremal
        change sSup (affineExact budget profile) ≤ _
        apply csSup_le (affine_nonempty budget profile)
        intro q hq
        rcases hq with ⟨C, hCrank, hCprofile, hCcard⟩
        have hp : ∀ x ∈ C.columns, IsProfile L profile x := by
          intro x hx
          rcases hCprofile x hx with ⟨p, hpEq, hpx⟩
          change p = profile at hpEq
          simpa [hpEq] using hpx
        calc
          q = C.columns.card := hCcard.symm
          _ ≤ ProfileExtremal L budget {p | p = profile} :=
            ExactProfileCardinalityLe L budget profile C
              ((AffineRankSandwich C).1.trans hCrank) hp
          _ ≤ ProfileBoxSum L budget profile :=
            (CIdealBound (ZMod 2) hs L budget 0 profile).2.1
      have affine_bdd (budget : Nat) (profile : Fin s → Nat) :
          BddAbove (affineExact budget profile) := by
        refine ⟨ProfileBoxSum L budget profile, ?_⟩
        intro q hq
        rcases hq with ⟨C, hCrank, hCprofile, hCcard⟩
        have hp : ∀ x ∈ C.columns, IsProfile L profile x := by
          intro x hx
          rcases hCprofile x hx with ⟨p, hpEq, hpx⟩
          change p = profile at hpEq
          simpa [hpEq] using hpx
        calc
          q = C.columns.card := hCcard.symm
          _ ≤ ProfileExtremal L budget {p | p = profile} :=
            ExactProfileCardinalityLe L budget profile C
              ((AffineRankSandwich C).1.trans hCrank) hp
          _ ≤ ProfileBoxSum L budget profile :=
            (CIdealBound (ZMod 2) hs L budget 0 profile).2.1
      have affine_attained (budget : Nat) (profile : Fin s → Nat) :
          ∃ C : VectorFamily F,
            AffineRank C ≤ budget ∧
            (∀ x ∈ C.columns, IsProfile L profile x) ∧
            C.columns.card =
              AffineProfileExtremal L budget {p | p = profile} := by
        have hmem :
            sSup (affineExact budget profile) ∈
              affineExact budget profile :=
          Nat.sSup_mem (affine_nonempty budget profile)
            (affine_bdd budget profile)
        rcases hmem with ⟨C, hCrank, hCprofile, hCcard⟩
        refine ⟨C, hCrank, ?_, hCcard⟩
        intro x hx
        rcases hCprofile x hx with ⟨p, hpEq, hpx⟩
        change p = profile at hpEq
        simpa [hpEq] using hpx
      have base_pos (profile : Fin s → Nat) (q : Nat)
          (hprofileq : ∑ i, profile i ≤ q) :
          0 < ProfileBaseCount L q profile := by
        have hlabel : 0 < LabelProduct L profile := by
          unfold LabelProduct
          apply Finset.prod_pos
          intro i _
          exact pow_pos (Finset.card_pos.mpr (L.nonempty i)) _
        have hmulti : 0 < ProfileMultinomial q profile := by
          simp only [ProfileMultinomial, if_pos hprofileq]
          exact Nat.multinomial_pos _ _
        exact Nat.mul_pos hmulti hlabel
      let a : Nat → Nat := fun t =>
        AffineProfileExtremal L (t + AffineProfileShift L)
            {p | p = k} - ProfileBaseCount L t k
      have defect_step (t : Nat) (ht : Q0 ≤ t) :
          ProfileBaseCount L (t + 1) k ≤
              AffineProfileExtremal L
                (t + 1 + AffineProfileShift L) {p | p = k} ∧
            ProfileBaseCount L t k ≤
              AffineProfileExtremal L
                (t + AffineProfileShift L) {p | p = k} ∧
            a (t + 1) ≤ a t := by
        have hdec : ∀ i, 0 < k i →
            AffineProfileExtremal L
                (t + 1 - 1 + AffineProfileShift L)
                {p | p = ProfileDecrement k i} =
              ProfileBaseCount L (t + 1 - 1)
                (ProfileDecrement k i) := by
          intro i hi
          have hs := (hsmall i hi t (by
            have := hQ0dec i
            omega)).1
          simpa using hs
        have hd :=
          AffineProfileDefectMonotone L k (t + 1) hs hregimeL
            (by simpa [hsum] using hm2) (by
              rw [hsum]
              have := hQ0weight
              omega) hdec
        simpa [a] using hd
      have hmono : ∀ t, Q0 ≤ t → a (t + 1) ≤ a t :=
        fun t ht => (defect_step t ht).2.2
      have rowCount_pos (C : VectorFamily F)
          (hCprofile : ∀ x ∈ C.columns, IsProfile L k x)
          (hCcardpos : 0 < C.columns.card) :
          0 < C.rowCount := by
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hCcardpos
        by_contra hrow
        have hrowzero : C.rowCount = 0 := Nat.eq_zero_of_not_pos hrow
        have hkzero : ∀ i, k i = 0 := by
          intro i
          rw [← (hCprofile x hx).1 i]
          apply Finset.card_eq_zero.mpr
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p
          exact Fin.elim0 (hrowzero ▸ p)
        have : (∑ i, k i) = 0 := by simp [hkzero]
        omega
      have hflat : ∀ t, Q0 ≤ t →
          a (t + 1) = a t → a (t + 1) = 0 := by
        intro t ht hEq
        have hstep := defect_step t ht
        obtain ⟨C, hCrank, hCprofile, hCcard⟩ :=
          affine_attained (t + 1 + AffineProfileShift L) k
        have hbasepositive :
            0 < ProfileBaseCount L (t + 1) k :=
          base_pos k (t + 1) (by
            rw [hsum]
            have := hQ0weight
            omega)
        have hCcardpos : 0 < C.columns.card := by
          rw [hCcard]
          exact lt_of_lt_of_le hbasepositive hstep.1
        have hrowpos := rowCount_pos C hCprofile hCcardpos
        rcases C with ⟨rowCount, columns⟩
        cases rowCount with
        | zero => simp at hrowpos
        | succ n =>
          have hind : ∀ i, 0 < k i →
              AffineProfileExtremal L
                    (t + 1 - 1 + AffineProfileShift L)
                    {p | p = ProfileDecrement k i} =
                  ProfileBaseCount L (t + 1 - 1)
                    (ProfileDecrement k i) ∧
                AffineProfileExtremal L
                    (t + 1 - 2 + AffineProfileShift L)
                    {p | p = ProfileDecrement k i} =
                  ProfileBaseCount L (t + 1 - 2)
                    (ProfileDecrement k i) ∧
                ∀ D : VectorFamily F,
                  AffineRank D ≤ t + 1 - 1 + AffineProfileShift L →
                  (∀ x ∈ D.columns,
                    IsProfile L (ProfileDecrement k i) x) →
                  D.columns.card =
                      ProfileBaseCount L (t + 1 - 1)
                        (ProfileDecrement k i) →
                  (SupportRows D).card = t + 1 - 1 := by
            intro i hi
            have hs1 := hsmall i hi t (by
              have := hQ0dec i
              omega)
            have hs2 := hsmall i hi (t - 1) (by
              have := hQ0dec i
              omega)
            simpa using ⟨hs1.1, hs2.1, hs1.2⟩
          have hstrict :=
            AffineProfileStrictEquality L k (t + 1) columns hs hregimeL
              (by simpa [hsum] using hm2)
              (by
                rw [hsum]
                have := hQ0weight
                omega)
              hCrank hCprofile hCcard (by simpa [a] using hEq) hind
          change
            AffineProfileExtremal L
                (t + 1 + AffineProfileShift L) {p | p = k} -
              ProfileBaseCount L (t + 1) k = 0
          rw [hstrict.1]
          exact Nat.sub_self _
      have hzero :
          ∀ t, Q0 + a Q0 ≤ t → a t = 0 :=
        EventuallyZeroOfStrictDescent a Q0 hmono hflat
      have hbox :
          ProfileBoxSum L (Q0 + AffineProfileShift L) k ≤ H := by
        have hshiftcases :
            AffineProfileShift L = 0 ∨ AffineProfileShift L = 1 := by
          omega
        rcases hshiftcases with hshift0 | hshift1
        · rw [hshift0, Nat.add_zero]
          unfold ProfileBoxSum H
          apply Finset.sum_le_sum
          intro p hp
          have hprod :
              LabelProduct L p = ∏ i, labelCard i ^ p i := by
            unfold LabelProduct
            apply Finset.prod_congr rfl
            intro i _
            rw [hcards i]
          rw [hprod]
          exact Nat.mul_le_mul_right _
            (Nat.le_add_right (ProfileMultinomial Q0 p) _)
        · rw [hshift1]
          unfold ProfileBoxSum H
          apply Finset.sum_le_sum
          intro p hp
          have hprod :
              LabelProduct L p = ∏ i, labelCard i ^ p i := by
            unfold LabelProduct
            apply Finset.prod_congr rfl
            intro i _
            rw [hcards i]
          rw [hprod]
          exact Nat.mul_le_mul_right _
            (Nat.le_add_left (ProfileMultinomial (Q0 + 1) p) _)
      have haQ0 : a Q0 ≤ H := by
        calc
          a Q0 ≤
              AffineProfileExtremal L
                (Q0 + AffineProfileShift L) {p | p = k} :=
            Nat.sub_le _ _
          _ ≤ ProfileBoxSum L (Q0 + AffineProfileShift L) k :=
            affine_upper _ _
          _ ≤ H := hbox
      have zero_from_star (t : Nat) (ht : Qstar ≤ t) : a t = 0 := by
        apply hzero t
        dsimp [Qstar] at ht
        omega
      have normalized_rigidity (t : Nat) (ht : Qstar + 1 ≤ t)
          (C : VectorFamily F)
          (hCrank : AffineRank C ≤ t + AffineProfileShift L)
          (hCprofile : ∀ x ∈ C.columns, IsProfile L k x)
          (hCcard :
            C.columns.card =
              AffineProfileExtremal L (t + AffineProfileShift L)
                {p | p = k}) :
          (SupportRows C).card = t := by
        have hzt := zero_from_star t (by omega)
        have hzprev := zero_from_star (t - 1) (by
          dsimp [Qstar] at ht ⊢
          omega)
        have hstep := defect_step (t - 1) (by
          dsimp [Qstar] at ht
          omega)
        have hbasepositive :
            0 < ProfileBaseCount L t k :=
          base_pos k t (by
            rw [hsum]
            dsimp [Qstar] at ht
            have := hQ0weight
            omega)
        have hCcardpos : 0 < C.columns.card := by
          rw [hCcard]
          have htpos : 0 < t := by
            dsimp [Qstar] at ht
            omega
          exact lt_of_lt_of_le hbasepositive (by
            simpa [Nat.sub_add_cancel htpos] using hstep.1)
        have hrowpos := rowCount_pos C hCprofile hCcardpos
        rcases C with ⟨rowCount, columns⟩
        cases rowCount with
        | zero => simp at hrowpos
        | succ n =>
          have hind : ∀ i, 0 < k i →
              AffineProfileExtremal L
                    (t - 1 + AffineProfileShift L)
                    {p | p = ProfileDecrement k i} =
                  ProfileBaseCount L (t - 1)
                    (ProfileDecrement k i) ∧
                AffineProfileExtremal L
                    (t - 2 + AffineProfileShift L)
                    {p | p = ProfileDecrement k i} =
                  ProfileBaseCount L (t - 2)
                    (ProfileDecrement k i) ∧
                ∀ D : VectorFamily F,
                  AffineRank D ≤ t - 1 + AffineProfileShift L →
                  (∀ x ∈ D.columns,
                    IsProfile L (ProfileDecrement k i) x) →
                  D.columns.card =
                      ProfileBaseCount L (t - 1)
                        (ProfileDecrement k i) →
                  (SupportRows D).card = t - 1 := by
            intro i hi
            have hs1 := hsmall i hi (t - 1) (by
              have := hQ0dec i
              dsimp [Qstar] at ht
              omega)
            have hs2 := hsmall i hi (t - 2) (by
              have := hQ0dec i
              dsimp [Qstar] at ht
              omega)
            exact ⟨hs1.1, hs2.1, hs1.2⟩
          have hdefeq :
              AffineProfileExtremal L
                    (t + AffineProfileShift L) {p | p = k} -
                  ProfileBaseCount L t k =
                AffineProfileExtremal L
                    (t - 1 + AffineProfileShift L) {p | p = k} -
                  ProfileBaseCount L (t - 1) k := by
            simpa [a] using hzt.trans hzprev.symm
          exact
            (AffineProfileStrictEquality L k t columns hs hregimeL
              (by simpa [hsum] using hm2)
              (by
                rw [hsum]
                dsimp [Qstar] at ht
                have := hQ0weight
                omega)
              hCrank hCprofile hCcard hdefeq hind).2.1
      let t := r - AffineProfileShift L
      have htstar : Qstar + 1 ≤ t := by
        dsimp [t]
        omega
      have htrecover : t + AffineProfileShift L = r := by
        dsimp [t]
        omega
      have hzt : a t = 0 := zero_from_star t (by omega)
      have hbasele :
          ProfileBaseCount L t k ≤
            AffineProfileExtremal L (t + AffineProfileShift L)
              {p | p = k} := by
        have hstep := defect_step (t - 1) (by
          dsimp [Qstar] at htstar
          omega)
        have htpos : 0 < t := by
          dsimp [Qstar] at htstar
          omega
        simpa [Nat.sub_add_cancel htpos] using hstep.1
      have heqnorm :
          AffineProfileExtremal L (t + AffineProfileShift L)
              {p | p = k} =
            ProfileBaseCount L t k := by
        dsimp [a] at hzt
        have hzt' :
            AffineProfileExtremal L (t + AffineProfileShift L)
                  {p | p = k} -
                ProfileBaseCount L t k = 0 := by
          simpa only [Set.setOf_eq_eq_singleton] using hzt
        omega
      refine ⟨?_, ?_, ?_⟩
      · intro hkzero
        have : (∑ i, k i) = 0 := by simp [hkzero]
        omega
      · intro hlarge
        have hlargeL : s = 1 ∧ ∃ i, 1 < (L.labels i).card := by
          rcases hlarge with ⟨hsone, i, hi⟩
          exact ⟨hsone, i, by simpa [hcards i] using hi⟩
        have hshift : AffineProfileShift L = 1 := by
          simp [AffineProfileShift, hlargeL]
        constructor
        · rw [← htrecover, heqnorm]
          simp [ProfileBaseCount, t, hshift]
        · intro C hCrank hCprofile hCcard _
          have hsupp :=
            normalized_rigidity t htstar C (by
              simpa [htrecover] using hCrank) hCprofile (by
                simpa [htrecover] using hCcard)
          simpa [t, hshift] using hsupp
      · intro hsingleCard
        have hsingleL : ∀ i, (L.labels i).card = 1 :=
          fun i => (hcards i).trans (hsingleCard i)
        have hshift : AffineProfileShift L = 0 := by
          simp [AffineProfileShift, hsingleL]
        constructor
        · rw [← htrecover, heqnorm]
          simp [ProfileBaseCount, LabelProduct, hsingleL, t, hshift]
        · intro C hCrank hCprofile hCcard _
          have hsupp :=
            normalized_rigidity t htstar C (by
              simpa [htrecover] using hCrank) hCprofile (by
                simpa [htrecover] using hCcard)
          simpa [t, hshift] using hsupp
    by_cases hlargeCard : s = 1 ∧ ∃ i, 1 < labelCard i
    · have hlargeL : s = 1 ∧ ∃ i, 1 < (L.labels i).card := by
        rcases hlargeCard with ⟨hsone, i, hi⟩
        exact ⟨hsone, i, by simpa [hcards i] using hi⟩
      have hshift : AffineProfileShift L = 1 := by
        simp [AffineProfileShift, hlargeL]
      have smaller_exact (i : Fin s) (hi : 0 < k i) (t : Nat)
          (ht : decQ i ≤ t) :
          AffineProfileExtremal L (t + AffineProfileShift L)
              {p | p = ProfileDecrement k i} =
                ProfileBaseCount L t (ProfileDecrement k i) ∧
            ∀ D : VectorFamily F,
              AffineRank D ≤ t + AffineProfileShift L →
              (∀ x ∈ D.columns, IsProfile L (ProfileDecrement k i) x) →
              D.columns.card =
                ProfileBaseCount L t (ProfileDecrement k i) →
              (SupportRows D).card = t := by
        have hspec :=
          (decQ_spec i hi).2 F L hcards hregimeCard
            (t + AffineProfileShift L) (by omega)
        have hcase := hspec.2.1 hlargeCard
        constructor
        · simpa [hshift, ProfileBaseCount] using hcase.1
        · intro D hDrank hDprofile hDcard
          have hDcard' :
              D.columns.card =
                AffineProfileExtremal L (t + AffineProfileShift L)
                  {p | p = ProfileDecrement k i} := by
            rw [hcase.1]
            simpa [hshift, ProfileBaseCount] using hDcard
          have hsupp :=
            hcase.2 D hDrank hDprofile hDcard' (by
              rw [decrement_sum i hi]
              omega)
          simpa [hshift] using hsupp
      simpa [hsum] using
        finish (by
          unfold AffineProfileShift
          split <;> simp) smaller_exact
    · have hsingleCard : ∀ i, labelCard i = 1 := by
        rcases hregimeCard with hsone | hsingle
        · intro i
          have hpos := hlabelCard i
          by_contra hne
          have hlarge : 1 < labelCard i := by omega
          exact hlargeCard ⟨hsone, i, hlarge⟩
        · exact hsingle
      have hsingleL : ∀ i, (L.labels i).card = 1 :=
        fun i => (hcards i).trans (hsingleCard i)
      have hshift : AffineProfileShift L = 0 := by
        simp [AffineProfileShift, hlargeCard, hcards]
      have smaller_exact (i : Fin s) (hi : 0 < k i) (t : Nat)
          (ht : decQ i ≤ t) :
          AffineProfileExtremal L (t + AffineProfileShift L)
              {p | p = ProfileDecrement k i} =
                ProfileBaseCount L t (ProfileDecrement k i) ∧
            ∀ D : VectorFamily F,
              AffineRank D ≤ t + AffineProfileShift L →
              (∀ x ∈ D.columns, IsProfile L (ProfileDecrement k i) x) →
              D.columns.card =
                ProfileBaseCount L t (ProfileDecrement k i) →
              (SupportRows D).card = t := by
        have hspec :=
          (decQ_spec i hi).2 F L hcards hregimeCard
            (t + AffineProfileShift L) (by omega)
        have hcase := hspec.2.2 hsingleCard
        constructor
        · simpa [hshift, ProfileBaseCount, LabelProduct, hsingleL] using
            hcase.1
        · intro D hDrank hDprofile hDcard
          have hDcard' :
              D.columns.card =
                AffineProfileExtremal L (t + AffineProfileShift L)
                  {p | p = ProfileDecrement k i} := by
            rw [hcase.1]
            simpa [hshift, ProfileBaseCount, LabelProduct, hsingleL] using
              hDcard
          have hsupp :=
            hcase.2 D hDrank hDprofile hDcard' (by
              rw [decrement_sum i hi]
              omega)
          simpa [hshift] using hsupp
      simpa [hsum] using
        finish (by
          unfold AffineProfileShift
          split <;> simp) smaller_exact
