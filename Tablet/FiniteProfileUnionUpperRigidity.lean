import Tablet.ExactProfileCardinalityLe
import Tablet.ExactProfileSaturation
import Tablet.FiniteProfileThreshold
import Tablet.FinsetSummandEquality
import Tablet.IsShiftedProfile
import Tablet.LabelProduct
import Tablet.LinearRank
import Tablet.ProfilePartPartition
import Tablet.SupportRows
import Tablet.ZeroProfileIff

-- [TABLET NODE: FiniteProfileUnionUpperRigidity]
theorem FiniteProfileUnionUpperRigidity
    {s : Nat} (S : Finset (Fin s → Nat)) (hS : S.Nonempty)
    (labelCard : Fin s → Nat)
    (hlabelCard : ∀ i, 0 < labelCard i)
    (hregime : s = 1 ∨ ∀ i, labelCard i = 1) :
    ∃ R : Nat, 1 ≤ R ∧
      ∀ (F : Type) [inst : Field F] (L : LabelFamily F s),
        (∀ i, (L.labels i).card = labelCard i) →
        ∀ r, R ≤ r →
          ((∀ k ∈ S.erase 0, IsShiftedProfile L k) →
            ProfileExtremal L r (↑S : Set (Fin s → Nat)) ≤
                ∑ k ∈ S, ProfileMultinomial (r + 1) k ∧
              ∀ C : VectorFamily F,
                LinearRank C ≤ r →
                (∀ x ∈ C.columns,
                  IsProfileUnion L (↑S : Set (Fin s → Nat)) x) →
                C.columns.card =
                    ∑ k ∈ S, ProfileMultinomial (r + 1) k →
                ∀ k ∈ S.erase 0,
                  (ProfilePart L k C).columns.card =
                      ProfileMultinomial (r + 1) k ∧
                    LinearRank (ProfilePart L k C) = r ∧
                    (SupportRows (ProfilePart L k C)).card = r + 1 ∧
                    ∀ h ∈ S.erase 0,
                      SupportRows (ProfilePart L h C) =
                        SupportRows (ProfilePart L k C)) ∧
          ((∀ k ∈ S.erase 0, ¬ IsShiftedProfile L k) →
            ProfileExtremal L r (↑S : Set (Fin s → Nat)) ≤
                ∑ k ∈ S,
                  ProfileMultinomial r k * LabelProduct L k ∧
              ∀ C : VectorFamily F,
                LinearRank C ≤ r →
                (∀ x ∈ C.columns,
                  IsProfileUnion L (↑S : Set (Fin s → Nat)) x) →
                C.columns.card =
                    ∑ k ∈ S,
                      ProfileMultinomial r k * LabelProduct L k →
                ∀ k ∈ S.erase 0,
                  (ProfilePart L k C).columns.card =
                      ProfileMultinomial r k * LabelProduct L k ∧
                    LinearRank (ProfilePart L k C) = r ∧
                    (SupportRows (ProfilePart L k C)).card = r ∧
                    ∀ h ∈ S.erase 0,
                      SupportRows (ProfilePart L h C) =
                        SupportRows (ProfilePart L k C)) := by
-- BODY
  classical
  obtain ⟨R, hR, hsize, hthreshold⟩ :=
    FiniteProfileThreshold S labelCard hlabelCard hregime
  refine ⟨R, hR, ?_⟩
  intro F inst L hcards r hr
  have hregimeL :
      s = 1 ∨ ∀ i, (L.labels i).card = 1 := by
    rcases hregime with hs | hone
    · exact Or.inl hs
    · exact Or.inr fun i => (hcards i).trans (hone i)
  have hthreshold' := hthreshold F L hcards r hr
  have hmultiZero (n : Nat) :
      ProfileMultinomial (s := s) n 0 = 1 := by
    simp [ProfileMultinomial, Nat.multinomial]
    exact Nat.div_self (Nat.factorial_pos n)
  have hproductZero :
      LabelProduct L (0 : Fin s → Nat) = 1 := by
    simp [LabelProduct]
  have positive_weight {k : Fin s → Nat} (hk0 : k ≠ 0) :
      0 < ∑ i, k i := by
    by_contra hnot
    have hzero : ∀ i, k i = 0 := by
      intro i
      have hle : k i ≤ ∑ j, k j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      omega
    exact hk0 (funext hzero)
  have common_support
      (C : VectorFamily F)
      (hpartMem :
        ∀ k ∈ S,
          (ProfilePart L k C).rowCount = C.rowCount ∧
            ∀ x, x ∈ (ProfilePart L k C).columns ↔
              x ∈ C.columns ∧ IsProfile L k x)
      (hCrank : LinearRank C ≤ r)
      (hpartRanks :
        ∀ k ∈ S.erase 0, LinearRank (ProfilePart L k C) = r) :
      ∀ k ∈ S.erase 0, ∀ h ∈ S.erase 0,
        SupportRows (ProfilePart L h C) =
          SupportRows (ProfilePart L k C) := by
    have span_eq_total (k : Fin s → Nat) (hk : k ∈ S.erase 0) :
        Submodule.span F
            ((C.columns.filter fun x => IsProfile L k x) :
              Set (Fin C.rowCount → F)) =
          Submodule.span F
            (C.columns : Set (Fin C.rowCount → F)) := by
      have hspan :
          Submodule.span F
              ((C.columns.filter fun x => IsProfile L k x) :
                Set (Fin C.rowCount → F)) ≤
            Submodule.span F
              (C.columns : Set (Fin C.rowCount → F)) := by
        exact Submodule.span_mono (Finset.filter_subset _ _)
      apply Submodule.eq_of_le_of_finrank_le hspan
      have hpartRank := hpartRanks k hk
      unfold LinearRank at hCrank hpartRank
      simp only [ProfilePart] at hpartRank
      exact hCrank.trans_eq hpartRank.symm
    intro k hk h hh
    have hspan :
        Submodule.span F
            ((C.columns.filter fun x => IsProfile L h x) :
              Set (Fin C.rowCount → F)) =
          Submodule.span F
            ((C.columns.filter fun x => IsProfile L k x) :
              Set (Fin C.rowCount → F)) :=
      (span_eq_total h hh).trans (span_eq_total k hk).symm
    change
      (Finset.univ.filter fun j =>
        ∃ x ∈ C.columns.filter (fun x => IsProfile L h x), x j ≠ 0) =
      (Finset.univ.filter fun j =>
        ∃ x ∈ C.columns.filter (fun x => IsProfile L k x), x j ≠ 0)
    apply Finset.ext
    intro j
    simp only [SupportRows, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, hxj⟩
      by_contra hj
      have hallzero :
          ∀ y ∈ C.columns.filter (fun y => IsProfile L k y),
            y j = 0 := by
        intro y hy
        by_contra hyj
        exact hj ⟨y, Finset.mem_filter.mp hy, hyj⟩
      have hxspan :
          x ∈ Submodule.span F
            ((C.columns.filter fun y => IsProfile L k y) :
              Set (Fin C.rowCount → F)) := by
        rw [← hspan]
        exact Submodule.subset_span (Finset.mem_filter.mpr hx)
      have hxzero : x j = 0 := by
        refine Submodule.span_induction
          (p := fun y _ => y j = 0) ?_ ?_ ?_ ?_ hxspan
        · intro y hy
          exact hallzero y hy
        · simp
        · intro y z _ _ hy hz
          simp [hy, hz]
        · intro a y _ hy
          simp [hy]
      exact hxj hxzero
    · rintro ⟨x, hx, hxj⟩
      by_contra hj
      have hallzero :
          ∀ y ∈ C.columns.filter (fun y => IsProfile L h y),
            y j = 0 := by
        intro y hy
        by_contra hyj
        exact hj ⟨y, Finset.mem_filter.mp hy, hyj⟩
      have hxspan :
          x ∈ Submodule.span F
            ((C.columns.filter fun y => IsProfile L h y) :
              Set (Fin C.rowCount → F)) := by
        rw [hspan]
        exact Submodule.subset_span (Finset.mem_filter.mpr hx)
      have hxzero : x j = 0 := by
        refine Submodule.span_induction
          (p := fun y _ => y j = 0) ?_ ?_ ?_ ?_ hxspan
        · intro y hy
          exact hallzero y hy
        · simp
        · intro y z _ _ hy hz
          simp [hy, hz]
        · intro a y _ hy
          simp [hy]
      exact hxj hxzero
  refine ⟨?_, ?_⟩
  · intro hshifted
    have shiftedData
        (C : VectorFamily F)
        (hCrank : LinearRank C ≤ r)
        (hadmissible :
          ∀ x ∈ C.columns,
            IsProfileUnion L (↑S : Set (Fin s → Nat)) x) :
        (∀ k ∈ S,
          (ProfilePart L k C).columns.card ≤
            ProfileMultinomial (r + 1) k) ∧
        (∀ k ∈ S,
          (ProfilePart L k C).rowCount = C.rowCount ∧
            ∀ x, x ∈ (ProfilePart L k C).columns ↔
              x ∈ C.columns ∧ IsProfile L k x) ∧
        (∀ k ∈ S,
          LinearRank (ProfilePart L k C) ≤ LinearRank C) ∧
        C.columns.card =
          ∑ k ∈ S, (ProfilePart L k C).columns.card := by
      obtain ⟨hpartMem, hpartRank, _, _, hpartCard⟩ :=
        ProfilePartPartition L S C hadmissible
      refine ⟨?_, hpartMem, hpartRank, hpartCard⟩
      intro k hk
      by_cases hk0 : k = 0
      · subst k
        rw [hmultiZero]
        rw [Finset.card_le_one]
        intro x hx y hy
        have hxprofile := ((hpartMem 0 hk).2 x).mp hx |>.2
        have hyprofile := ((hpartMem 0 hk).2 y).mp hy |>.2
        rw [(ZeroProfileIff L x).mp hxprofile,
          (ZeroProfileIff L y).mp hyprofile]
      · have hkerase : k ∈ S.erase 0 :=
          Finset.mem_erase.mpr ⟨hk0, hk⟩
        have hprofile :
            ∀ x ∈ (ProfilePart L k C).columns, IsProfile L k x :=
          fun x hx => ((hpartMem k hk).2 x).mp hx |>.2
        have hpartRankLe :
            LinearRank (ProfilePart L k C) ≤ r :=
          (hpartRank k hk).trans hCrank
        exact
          (ExactProfileCardinalityLe L r k (ProfilePart L k C)
              hpartRankLe hprofile).trans_eq
            ((hthreshold' k hkerase).1
              (hshifted k hkerase)).1
    let attainable :=
      AttainableCardinalities (LinearRank (F := F))
        (fun _ x => IsProfileUnion L (↑S : Set (Fin s → Nat)) x) r
    have attainable_nonempty : attainable.Nonempty := by
      let C : VectorFamily F := { rowCount := 0, columns := ∅ }
      refine ⟨0, C, ?_, ?_, rfl⟩
      · simp [LinearRank, C]
      · simp [C]
    constructor
    · unfold ProfileExtremal
      change sSup attainable ≤ _
      apply csSup_le attainable_nonempty
      intro m hm
      rcases hm with ⟨C, hCrank, hadmissible, rfl⟩
      obtain ⟨hpartBound, _, _, hpartCard⟩ :=
        shiftedData C hCrank hadmissible
      calc
        C.columns.card =
            ∑ k ∈ S, (ProfilePart L k C).columns.card :=
          hpartCard
        _ ≤ ∑ k ∈ S, ProfileMultinomial (r + 1) k :=
          Finset.sum_le_sum hpartBound
    · intro C hCrank hadmissible hCcard
      obtain ⟨hpartBound, hpartMem, hpartRank, hpartCard⟩ :=
        shiftedData C hCrank hadmissible
      have hsum :
          (∑ k ∈ S, (ProfilePart L k C).columns.card) =
            ∑ k ∈ S, ProfileMultinomial (r + 1) k :=
        hpartCard.symm.trans hCcard
      have hpartCardEq :
          ∀ k ∈ S,
            (ProfilePart L k C).columns.card =
              ProfileMultinomial (r + 1) k := by
        intro k hk
        exact FinsetSummandEquality S
          (fun q => (ProfilePart L q C).columns.card)
          (fun q => ProfileMultinomial (r + 1) q)
          hpartBound hsum hk
      have hpartFacts :
          ∀ k ∈ S.erase 0,
            (ProfilePart L k C).columns.card =
                ProfileMultinomial (r + 1) k ∧
              LinearRank (ProfilePart L k C) = r ∧
              (SupportRows (ProfilePart L k C)).card = r + 1 := by
        intro k hk
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
        have hkS : k ∈ S := Finset.mem_of_mem_erase hk
        have hprofile :
            ∀ x ∈ (ProfilePart L k C).columns, IsProfile L k x :=
          fun x hx => ((hpartMem k hkS).2 x).mp hx |>.2
        have hpartRankLe :
            LinearRank (ProfilePart L k C) ≤ r :=
          (hpartRank k hkS).trans hCrank
        have hthresholdK :=
          (hthreshold' k hk).1 (hshifted k hk)
        have hsupport :
            (SupportRows (ProfilePart L k C)).card = r + 1 :=
          hthresholdK.2 (ProfilePart L k C) hpartRankLe hprofile
            ((hpartCardEq k hkS).trans hthresholdK.1.symm)
        obtain ⟨ell, hell, _⟩ := hshifted k hk
        have hlabelProduct : LabelProduct L k = 1 := by
          simp [LabelProduct, hell]
        have hfit :
            ∑ i, k i <
              (SupportRows (ProfilePart L k C)).card := by
          have := hsize k hkS
          omega
        have hsaturation :=
          ExactProfileSaturation L k (ProfilePart L k C) hprofile
            (positive_weight hk0) hfit
            (by
              rw [hsupport, hlabelProduct, Nat.mul_one]
              exact hpartCardEq k hkS)
            hregimeL
        have hpartRankEq :
            LinearRank (ProfilePart L k C) = r := by
          have := hsaturation.2.2.1 (hshifted k hk)
          rw [hsupport] at this
          omega
        exact ⟨hpartCardEq k hkS, hpartRankEq, hsupport⟩
      intro k hk
      refine ⟨(hpartFacts k hk).1, (hpartFacts k hk).2.1,
        (hpartFacts k hk).2.2, ?_⟩
      exact common_support C hpartMem hCrank
        (fun q hq => (hpartFacts q hq).2.1) k hk
  · intro hnonshifted
    have nonshiftedData
        (C : VectorFamily F)
        (hCrank : LinearRank C ≤ r)
        (hadmissible :
          ∀ x ∈ C.columns,
            IsProfileUnion L (↑S : Set (Fin s → Nat)) x) :
        (∀ k ∈ S,
          (ProfilePart L k C).columns.card ≤
            ProfileMultinomial r k * LabelProduct L k) ∧
        (∀ k ∈ S,
          (ProfilePart L k C).rowCount = C.rowCount ∧
            ∀ x, x ∈ (ProfilePart L k C).columns ↔
              x ∈ C.columns ∧ IsProfile L k x) ∧
        (∀ k ∈ S,
          LinearRank (ProfilePart L k C) ≤ LinearRank C) ∧
        C.columns.card =
          ∑ k ∈ S, (ProfilePart L k C).columns.card := by
      obtain ⟨hpartMem, hpartRank, _, _, hpartCard⟩ :=
        ProfilePartPartition L S C hadmissible
      refine ⟨?_, hpartMem, hpartRank, hpartCard⟩
      intro k hk
      by_cases hk0 : k = 0
      · subst k
        rw [hmultiZero, hproductZero]
        simp only [Nat.one_mul]
        rw [Finset.card_le_one]
        intro x hx y hy
        have hxprofile := ((hpartMem 0 hk).2 x).mp hx |>.2
        have hyprofile := ((hpartMem 0 hk).2 y).mp hy |>.2
        rw [(ZeroProfileIff L x).mp hxprofile,
          (ZeroProfileIff L y).mp hyprofile]
      · have hkerase : k ∈ S.erase 0 :=
          Finset.mem_erase.mpr ⟨hk0, hk⟩
        have hprofile :
            ∀ x ∈ (ProfilePart L k C).columns, IsProfile L k x :=
          fun x hx => ((hpartMem k hk).2 x).mp hx |>.2
        have hpartRankLe :
            LinearRank (ProfilePart L k C) ≤ r :=
          (hpartRank k hk).trans hCrank
        exact
          (ExactProfileCardinalityLe L r k (ProfilePart L k C)
              hpartRankLe hprofile).trans_eq
            ((hthreshold' k hkerase).2
              (hnonshifted k hkerase)).1
    let attainable :=
      AttainableCardinalities (LinearRank (F := F))
        (fun _ x => IsProfileUnion L (↑S : Set (Fin s → Nat)) x) r
    have attainable_nonempty : attainable.Nonempty := by
      let C : VectorFamily F := { rowCount := 0, columns := ∅ }
      refine ⟨0, C, ?_, ?_, rfl⟩
      · simp [LinearRank, C]
      · simp [C]
    constructor
    · unfold ProfileExtremal
      change sSup attainable ≤ _
      apply csSup_le attainable_nonempty
      intro m hm
      rcases hm with ⟨C, hCrank, hadmissible, rfl⟩
      obtain ⟨hpartBound, _, _, hpartCard⟩ :=
        nonshiftedData C hCrank hadmissible
      calc
        C.columns.card =
            ∑ k ∈ S, (ProfilePart L k C).columns.card :=
          hpartCard
        _ ≤ ∑ k ∈ S,
            ProfileMultinomial r k * LabelProduct L k :=
          Finset.sum_le_sum hpartBound
    · intro C hCrank hadmissible hCcard
      obtain ⟨hpartBound, hpartMem, hpartRank, hpartCard⟩ :=
        nonshiftedData C hCrank hadmissible
      have hsum :
          (∑ k ∈ S, (ProfilePart L k C).columns.card) =
            ∑ k ∈ S,
              ProfileMultinomial r k * LabelProduct L k :=
        hpartCard.symm.trans hCcard
      have hpartCardEq :
          ∀ k ∈ S,
            (ProfilePart L k C).columns.card =
              ProfileMultinomial r k * LabelProduct L k := by
        intro k hk
        exact FinsetSummandEquality S
          (fun q => (ProfilePart L q C).columns.card)
          (fun q => ProfileMultinomial r q * LabelProduct L q)
          hpartBound hsum hk
      have hpartFacts :
          ∀ k ∈ S.erase 0,
            (ProfilePart L k C).columns.card =
                ProfileMultinomial r k * LabelProduct L k ∧
              LinearRank (ProfilePart L k C) = r ∧
              (SupportRows (ProfilePart L k C)).card = r := by
        intro k hk
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
        have hkS : k ∈ S := Finset.mem_of_mem_erase hk
        have hprofile :
            ∀ x ∈ (ProfilePart L k C).columns, IsProfile L k x :=
          fun x hx => ((hpartMem k hkS).2 x).mp hx |>.2
        have hpartRankLe :
            LinearRank (ProfilePart L k C) ≤ r :=
          (hpartRank k hkS).trans hCrank
        have hthresholdK :=
          (hthreshold' k hk).2 (hnonshifted k hk)
        have hsupport :
            (SupportRows (ProfilePart L k C)).card = r :=
          hthresholdK.2 (ProfilePart L k C) hpartRankLe hprofile
            ((hpartCardEq k hkS).trans hthresholdK.1.symm)
        have hfit :
            ∑ i, k i <
              (SupportRows (ProfilePart L k C)).card := by
          have := hsize k hkS
          omega
        have hsaturation :=
          ExactProfileSaturation L k (ProfilePart L k C) hprofile
            (positive_weight hk0) hfit
            (by
              rw [hsupport]
              exact hpartCardEq k hkS)
            hregimeL
        have hpartRankEq :
            LinearRank (ProfilePart L k C) = r := by
          have := hsaturation.2.2.2 (hnonshifted k hk)
          exact this.trans hsupport
        exact ⟨hpartCardEq k hkS, hpartRankEq, hsupport⟩
      intro k hk
      refine ⟨(hpartFacts k hk).1, (hpartFacts k hk).2.1,
        (hpartFacts k hk).2.2, ?_⟩
      exact common_support C hpartMem hCrank
        (fun q hq => (hpartFacts q hq).2.1) k hk
