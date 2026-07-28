import Tablet.FiniteProfileUnionUpperRigidity
import Tablet.FullProfileUnionCount
import Tablet.FullProfileUnionRankBounds
import Tablet.ProfilePartPartition
import Tablet.SupportRows
import Tablet.ZeroProfileIff

-- [TABLET NODE: CMultipleWeights]
theorem CMultipleWeights
    {s : Nat} (S : Finset (Fin s → Nat)) (hS : S.Nonempty)
    (labelCard : Fin s → Nat)
    (hlabelCard : ∀ i, 0 < labelCard i)
    (hregime : s = 1 ∨ ∀ i, labelCard i = 1) :
    ∃ R : Nat, 1 ≤ R ∧
      ∀ (F : Type) [inst : Field F] (L : LabelFamily F s),
        (∀ i, (L.labels i).card = labelCard i) →
        ((∀ k ∈ S.erase 0, IsShiftedProfile L k) ∨
          (∀ k ∈ S.erase 0, ¬ IsShiftedProfile L k)) →
        ∀ r, R ≤ r →
          (S.erase 0 = ∅ →
            ProfileExtremal L r (↑S : Set (Fin s → Nat)) = 1) ∧
          ((S.erase 0).Nonempty →
            (∀ k ∈ S.erase 0, IsShiftedProfile L k) →
            ProfileExtremal L r (↑S : Set (Fin s → Nat)) =
                ∑ k ∈ S, ProfileMultinomial (r + 1) k ∧
              ∀ C : VectorFamily F,
                LinearRank C ≤ r →
                (∀ x ∈ C.columns,
                  IsProfileUnion L (↑S : Set (Fin s → Nat)) x) →
                C.columns.card =
                    ProfileExtremal L r (↑S : Set (Fin s → Nat)) →
                (SupportRows C).card = r + 1) ∧
          ((S.erase 0).Nonempty →
            (∀ k ∈ S.erase 0, ¬ IsShiftedProfile L k) →
            ProfileExtremal L r (↑S : Set (Fin s → Nat)) =
                ∑ k ∈ S,
                  ProfileMultinomial r k * LabelProduct L k ∧
              ∀ C : VectorFamily F,
                LinearRank C ≤ r →
                (∀ x ∈ C.columns,
                  IsProfileUnion L (↑S : Set (Fin s → Nat)) x) →
                C.columns.card =
                    ProfileExtremal L r (↑S : Set (Fin s → Nat)) →
                (SupportRows C).card = r) := by
-- BODY
  classical
  obtain ⟨R, hR, hrigidity⟩ :=
    FiniteProfileUnionUpperRigidity S hS labelCard hlabelCard hregime
  refine ⟨R, hR, ?_⟩
  intro F inst L hcards _ r hr
  have hrigidity' := hrigidity F L hcards r hr
  let attainable : Set Nat :=
    AttainableCardinalities (LinearRank (F := F))
      (fun _ x => IsProfileUnion L (↑S : Set (Fin s → Nat)) x) r
  have attainable_bdd (hs : 0 < s) : BddAbove attainable := by
    let bound := ∑ k ∈ S, ProfileBoxSum L r k
    refine ⟨bound, ?_⟩
    intro q hq
    rcases hq with ⟨C, hCrank, hadmissible, hCcard⟩
    obtain ⟨hpartMem, hpartRank, _, _, hpartCard⟩ :=
      ProfilePartPartition L S C hadmissible
    calc
      q = C.columns.card := hCcard.symm
      _ = ∑ k ∈ S, (ProfilePart L k C).columns.card := hpartCard
      _ ≤ ∑ k ∈ S, ProfileBoxSum L r k := by
        apply Finset.sum_le_sum
        intro k hk
        calc
          (ProfilePart L k C).columns.card ≤
              ProfileExtremal L r {h | h = k} :=
            ExactProfileCardinalityLe L r k (ProfilePart L k C)
              ((hpartRank k hk).trans hCrank)
              (fun x hx => ((hpartMem k hk).2 x).mp hx |>.2)
          _ ≤ ProfileBoxSum L r k :=
            (CIdealBound (ZMod 2) hs L r 0 k).2.1
  have whole_support_eq
      (C : VectorFamily F)
      (hadmissible :
        ∀ x ∈ C.columns,
          IsProfileUnion L (↑S : Set (Fin s → Nat)) x)
      (k0 : Fin s → Nat) (hk0 : k0 ∈ S.erase 0)
      (hcommon :
        ∀ h ∈ S.erase 0,
          SupportRows (ProfilePart L h C) =
            SupportRows (ProfilePart L k0 C)) :
      SupportRows C = SupportRows (ProfilePart L k0 C) := by
    obtain ⟨hpartMem, _, _, hcover, _⟩ :=
      ProfilePartPartition L S C hadmissible
    change
      (Finset.univ.filter fun j =>
        ∃ x ∈ C.columns, x j ≠ 0) =
      (Finset.univ.filter fun j =>
        ∃ x ∈ C.columns.filter (fun x => IsProfile L k0 x), x j ≠ 0)
    apply Finset.ext
    intro j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hxC, hxj⟩
      rcases (hcover x).mp hxC with ⟨k, hkS, hxpart⟩
      have hkne : k ≠ 0 := by
        intro hkzero
        subst k
        have hxprofile :
            IsProfile L (fun _ => 0) x :=
          ((hpartMem 0 hkS).2 x).mp hxpart |>.2
        have hxzero : x = 0 := (ZeroProfileIff L x).mp hxprofile
        exact hxj (by simp [hxzero])
      have hk : k ∈ S.erase 0 := Finset.mem_erase.mpr ⟨hkne, hkS⟩
      have hjpart : j ∈ SupportRows (ProfilePart L k C) := by
        change
          j ∈ Finset.univ.filter fun j =>
            ∃ x ∈ C.columns.filter (fun x => IsProfile L k x), x j ≠ 0
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨x, ((hpartMem k hkS).2 x).mp hxpart, hxj⟩
      rw [hcommon k hk] at hjpart
      change
        j ∈ Finset.univ.filter fun j =>
          ∃ x ∈ C.columns.filter (fun x => IsProfile L k0 x), x j ≠ 0
        at hjpart
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using
        hjpart
    · rintro ⟨x, hxpart, hxj⟩
      exact ⟨x, hxpart.1, hxj⟩
  refine ⟨?_, ?_, ?_⟩
  · intro herase
    have hSeq : S = {0} := by
      rcases (Finset.erase_eq_empty_iff S 0).mp herase with hEmpty | hSingle
      · exact False.elim ((Finset.nonempty_iff_ne_empty.mp hS) hEmpty)
      · exact hSingle
    have hshifted : ∀ k ∈ S.erase 0, IsShiftedProfile L k := by
      simp [herase]
    have hmultiZero (n : Nat) :
        ProfileMultinomial (s := s) n 0 = 1 := by
      simp [ProfileMultinomial, Nat.multinomial]
      exact Nat.div_self (Nat.factorial_pos n)
    have hproductZero :
        LabelProduct L (0 : Fin s → Nat) = 1 := by
      simp [LabelProduct]
    have hsum :
        (∑ k ∈ S, ProfileMultinomial (r + 1) k) = 1 := by
      rw [hSeq]
      simp [hmultiZero]
    have hupper :
        ProfileExtremal L r (↑S : Set (Fin s → Nat)) ≤ 1 :=
      (hrigidity'.1 hshifted).1.trans_eq hsum
    have hpointwise : ∀ q ∈ attainable, q ≤ 1 := by
      intro q hq
      rcases hq with ⟨C, _, hadmissible, hCcard⟩
      calc
        q = C.columns.card := hCcard.symm
        _ ≤ 1 := by
          rw [Finset.card_le_one]
          intro x hx y hy
          have hxzero : x = 0 := by
            rcases hadmissible x hx with ⟨k, hkS, hxprofile⟩
            have hk : k = 0 := by simpa [hSeq] using hkS
            subst k
            exact (ZeroProfileIff L x).mp hxprofile
          have hyzero : y = 0 := by
            rcases hadmissible y hy with ⟨k, hkS, hyprofile⟩
            have hk : k = 0 := by simpa [hSeq] using hkS
            subst k
            exact (ZeroProfileIff L y).mp hyprofile
          exact hxzero.trans hyzero.symm
    have hfullMem : 1 ∈ attainable := by
      let C := FullProfileUnionFamily L r S
      refine ⟨C, ?_, ?_, ?_⟩
      · exact (FullProfileUnionRankBounds L S r).1
      · intro x hx
        exact ((FullProfileUnionCount L r S).1 x).mp hx
      · have hcount := (FullProfileUnionCount L r S).2
        dsimp [C]
        simpa [hSeq, hmultiZero, hproductZero] using hcount
    have hlower :
        1 ≤ ProfileExtremal L r (↑S : Set (Fin s → Nat)) := by
      unfold ProfileExtremal
      change 1 ≤ sSup attainable
      exact le_csSup ⟨1, hpointwise⟩ hfullMem
    exact le_antisymm hupper hlower
  · intro herase hshifted
    obtain ⟨k0, hk0⟩ := herase
    have hs : 0 < s := by
      by_contra hsnot
      have hs0 : s = 0 := Nat.eq_zero_of_not_pos hsnot
      subst s
      exact (Finset.mem_erase.mp hk0).1 (Subsingleton.elim k0 0)
    obtain ⟨ell, hlabels, _⟩ := hshifted k0 hk0
    have hproduct : ∀ k, LabelProduct L k = 1 := by
      intro k
      simp [LabelProduct, hlabels]
    let target := ∑ k ∈ S, ProfileMultinomial (r + 1) k
    have hupper :
        ProfileExtremal L r (↑S : Set (Fin s → Nat)) ≤ target :=
      (hrigidity'.1 hshifted).1
    have hfullMem : target ∈ attainable := by
      let C := FullProfileUnionFamily L (r + 1) S
      refine ⟨C, ?_, ?_, ?_⟩
      · exact (FullProfileUnionRankBounds L S r).2 hshifted |>.2
      · intro x hx
        exact ((FullProfileUnionCount L (r + 1) S).1 x).mp hx
      · have hcount := (FullProfileUnionCount L (r + 1) S).2
        dsimp [C, target]
        simpa [hproduct] using hcount
    have hextremal :
        ProfileExtremal L r (↑S : Set (Fin s → Nat)) = target := by
      apply le_antisymm hupper
      unfold ProfileExtremal
      change target ≤ sSup attainable
      exact le_csSup (attainable_bdd hs) hfullMem
    refine ⟨hextremal, ?_⟩
    intro C hCrank hadmissible hCcard
    have hpartFacts :=
      (hrigidity'.1 hshifted).2 C hCrank hadmissible
        (hCcard.trans hextremal) k0 hk0
    have hsupport :
        SupportRows C = SupportRows (ProfilePart L k0 C) :=
      whole_support_eq C hadmissible k0 hk0 hpartFacts.2.2.2
    rw [hsupport]
    exact hpartFacts.2.2.1
  · intro herase hnonshifted
    obtain ⟨k0, hk0⟩ := herase
    have hs : 0 < s := by
      by_contra hsnot
      have hs0 : s = 0 := Nat.eq_zero_of_not_pos hsnot
      subst s
      exact (Finset.mem_erase.mp hk0).1 (Subsingleton.elim k0 0)
    let target :=
      ∑ k ∈ S, ProfileMultinomial r k * LabelProduct L k
    have hupper :
        ProfileExtremal L r (↑S : Set (Fin s → Nat)) ≤ target :=
      (hrigidity'.2 hnonshifted).1
    have hfullMem : target ∈ attainable := by
      let C := FullProfileUnionFamily L r S
      refine ⟨C, ?_, ?_, ?_⟩
      · exact (FullProfileUnionRankBounds L S r).1
      · intro x hx
        exact ((FullProfileUnionCount L r S).1 x).mp hx
      · exact (FullProfileUnionCount L r S).2
    have hextremal :
        ProfileExtremal L r (↑S : Set (Fin s → Nat)) = target := by
      apply le_antisymm hupper
      unfold ProfileExtremal
      change target ≤ sSup attainable
      exact le_csSup (attainable_bdd hs) hfullMem
    refine ⟨hextremal, ?_⟩
    intro C hCrank hadmissible hCcard
    have hpartFacts :=
      (hrigidity'.2 hnonshifted).2 C hCrank hadmissible
        (hCcard.trans hextremal) k0 hk0
    have hsupport :
        SupportRows C = SupportRows (ProfilePart L k0 C) :=
      whole_support_eq C hadmissible k0 hk0 hpartFacts.2.2.2
    rw [hsupport]
    exact hpartFacts.2.2.1
