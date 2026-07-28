import Tablet.AffineProfileDefectMonotone
import Tablet.AffineProfileExtremal
import Tablet.AffineProfileShift
import Tablet.AffineRankPivot
import Tablet.CoordinateSlice
import Tablet.DeleteCoordinate
import Tablet.FixedCoordinateSliceDeletion
import Tablet.FullProfileConstruction
import Tablet.IsProfile
import Tablet.LabelFamily
import Tablet.ProfileBaseCount
import Tablet.ProfileCountPascal
import Tablet.ProfileDecrement
import Tablet.ProfileSliceDecomposition
import Tablet.ProfileSliceRankBound
import Tablet.ShiftedAffineSliceRecurrence
import Tablet.SupportRows

set_option maxHeartbeats 2000000

-- [TABLET NODE: AffineProfileStrictEquality]
theorem AffineProfileStrictEquality {F : Type} [Field F] {s n : Nat}
    (L : LabelFamily F s) (k : Fin s → Nat) (r : Nat)
    (C : Finset (Fin (n + 1) → F))
    (hs : 0 < s)
    (hregime : s = 1 ∨ ∀ i, (L.labels i).card = 1)
    (hweight : 2 ≤ ∑ i, k i)
    (hr : 2 * (∑ i, k i) < r)
    (hrank :
      AffineRank ({ rowCount := n + 1, columns := C } : VectorFamily F) ≤
        r + AffineProfileShift L)
    (hprofile : ∀ x ∈ C, IsProfile L k x)
    (hextremal :
      C.card =
        AffineProfileExtremal L (r + AffineProfileShift L)
          {k' | k' = k})
    (hdefect :
      AffineProfileExtremal L (r + AffineProfileShift L)
            {k' | k' = k} -
          ProfileBaseCount L r k =
        AffineProfileExtremal L (r - 1 + AffineProfileShift L)
              {k' | k' = k} -
            ProfileBaseCount L (r - 1) k)
    (hinduction : ∀ i, 0 < k i →
      AffineProfileExtremal L (r - 1 + AffineProfileShift L)
            {k' | k' = ProfileDecrement k i} =
          ProfileBaseCount L (r - 1) (ProfileDecrement k i) ∧
        AffineProfileExtremal L (r - 2 + AffineProfileShift L)
            {k' | k' = ProfileDecrement k i} =
          ProfileBaseCount L (r - 2) (ProfileDecrement k i) ∧
        ∀ D : VectorFamily F,
          AffineRank D ≤ r - 1 + AffineProfileShift L →
          (∀ x ∈ D.columns, IsProfile L (ProfileDecrement k i) x) →
          D.columns.card =
              ProfileBaseCount L (r - 1) (ProfileDecrement k i) →
          (SupportRows D).card = r - 1) :
    AffineProfileExtremal L (r + AffineProfileShift L) {k' | k' = k} =
        ProfileBaseCount L r k ∧
      (SupportRows
        ({ rowCount := n + 1, columns := C } : VectorFamily F)).card = r ∧
      ∃ p : Fin (n + 1),
        (CoordinateSlice C p 0).Nonempty ∧
        (CoordinateSlice C p 0).card =
          AffineProfileExtremal L (r - 1 + AffineProfileShift L)
            {k' | k' = k} ∧
        (∀ i, 0 < k i → ∀ a ∈ L.labels i,
          (CoordinateSlice C p a).card =
            ProfileBaseCount L (r - 1) (ProfileDecrement k i)) ∧
        ∃ S₀ : Finset (Fin n),
          S₀.card = r - 1 ∧
          (∀ i, 0 < k i → ∀ a ∈ L.labels i,
            SupportRows
                (DeleteCoordinate (CoordinateSlice C p a) p) = S₀) ∧
          SupportRows (DeleteCoordinate (CoordinateSlice C p 0) p) ⊆ S₀ := by
-- BODY
  classical
  let m : Nat := ∑ i, k i
  let E : Nat :=
    AffineProfileExtremal L (r + AffineProfileShift L) {h | h = k}
  let Eprev : Nat :=
    AffineProfileExtremal L (r - 1 + AffineProfileShift L) {h | h = k}
  let S : Nat :=
    ∑ i ∈ Finset.univ.filter (fun i => 0 < k i),
      (L.labels i).card *
        ProfileBaseCount L (r - 1) (ProfileDecrement k i)
  have hm : m = ∑ i, k i := rfl
  have hmpos : 0 < m := by
    dsimp [m]
    omega
  have hmle : m + 1 ≤ r := by
    dsimp [m]
    omega
  have hdecrement_r1 (i : Fin s) (hi : 0 < k i) :
      AffineProfileExtremal L (r - 1 + AffineProfileShift L)
          {h | h = ProfileDecrement k i} =
        ProfileBaseCount L (r - 1) (ProfileDecrement k i) :=
    (hinduction i hi).1
  have hdefect_bounds :=
    AffineProfileDefectMonotone L k r hs hregime hweight hmle
      hdecrement_r1
  have hbase_le_E :
      ProfileBaseCount L r k ≤ E := by
    simpa [E] using hdefect_bounds.1
  have hbaseprev_le_Eprev :
      ProfileBaseCount L (r - 1) k ≤ Eprev := by
    simpa [Eprev] using hdefect_bounds.2.1
  have hrec_le : E ≤ Eprev + S := by
    have hrec :=
      ShiftedAffineSliceRecurrence L k r hs hregime hweight hmle
    calc
      E ≤
          Eprev +
            ∑ i ∈ Finset.univ.filter (fun i => 0 < k i),
              (L.labels i).card *
                AffineProfileExtremal L
                  (r - 1 + AffineProfileShift L)
                  {h | h = ProfileDecrement k i} := by
        simpa [E, Eprev] using hrec
      _ = Eprev + S := by
        dsimp [S]
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        have hdec := hdecrement_r1 i (Finset.mem_filter.mp hi).2
        simpa only [Set.setOf_eq_eq_singleton] using
          congrArg (fun z => (L.labels i).card * z) hdec
  have hpascal :
      ProfileBaseCount L r k =
        ProfileBaseCount L (r - 1) k + S := by
    have hrpred : r - 1 + 1 = r := by omega
    simpa only [ProfileBaseCount, hrpred, S] using
      (ProfileCountPascal (F := F) (n := r - 1) L k)
  have hglobal : E = Eprev + S := by
    have hdefect' :
        E - ProfileBaseCount L r k =
          Eprev - ProfileBaseCount L (r - 1) k := by
      simpa [E, Eprev] using hdefect
    omega
  have decrement_sum (profile : Fin s → Nat) (i : Fin s)
      (hi : 0 < profile i) :
      ∑ j, ProfileDecrement profile i j = (∑ j, profile j) - 1 := by
    have hdec :=
      Finset.sum_update_of_mem (Finset.mem_univ i) profile
        (profile i - 1)
    have horig :=
      Finset.sum_update_of_mem (Finset.mem_univ i) profile (profile i)
    rw [Function.update_eq_self] at horig
    change (∑ j, Function.update profile i (profile i - 1) j) = _
    rw [hdec, horig]
    omega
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
  have base_strict (profile : Fin s → Nat) (q : Nat)
      (hprofilepos : 0 < ∑ i, profile i)
      (hprofileq : ∑ i, profile i ≤ q + 1) :
      ProfileBaseCount L q profile <
        ProfileBaseCount L (q + 1) profile := by
    obtain ⟨i, hi⟩ : ∃ i, 0 < profile i := by
      by_contra h
      push_neg at h
      have hz : ∀ i, profile i = 0 :=
        fun i => Nat.eq_zero_of_le_zero (h i)
      simp [hz] at hprofilepos
    have hdec_sum :
        ∑ j, ProfileDecrement profile i j =
          (∑ j, profile j) - 1 :=
      decrement_sum profile i hi
    have hdec_le :
        ∑ j, ProfileDecrement profile i j ≤ q := by
      rw [hdec_sum]
      omega
    have hterm_pos :
        0 <
          (L.labels i).card *
            ProfileBaseCount L q (ProfileDecrement profile i) :=
      Nat.mul_pos (Finset.card_pos.mpr (L.nonempty i))
        (base_pos (ProfileDecrement profile i) q hdec_le)
    have hsum_pos :
        0 <
          ∑ j ∈ Finset.univ.filter (fun j => 0 < profile j),
            (L.labels j).card *
              ProfileBaseCount L q (ProfileDecrement profile j) := by
      rw [Finset.sum_pos_iff]
      exact
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, hterm_pos⟩
    have hp := ProfileCountPascal (F := F) (n := q) L profile
    change
      ProfileBaseCount L (q + 1) profile =
        ProfileBaseCount L q profile +
          ∑ j ∈ Finset.univ.filter (fun j => 0 < profile j),
            (L.labels j).card *
              ProfileBaseCount L q (ProfileDecrement profile j) at hp
    omega
  have base_step (profile : Fin s → Nat) (q : Nat) :
      ProfileBaseCount L q profile ≤
        ProfileBaseCount L (q + 1) profile := by
    change
      ProfileMultinomial q profile * LabelProduct L profile ≤
        ProfileMultinomial (q + 1) profile * LabelProduct L profile
    rw [← ExactProfileCount L q profile,
      ← ExactProfileCount L (q + 1) profile]
    have hmono :=
      (LengthMonotonicity L {h | h = profile} q (ZMod 2) 0).1
    simpa [IsProfileUnion] using hmono
  have base_mono (profile : Fin s → Nat) {a b : Nat} (hab : a ≤ b) :
      ProfileBaseCount L a profile ≤ ProfileBaseCount L b profile := by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih => exact ih.trans (base_step profile b)
  let affineExact (t : Nat) (profile : Fin s → Nat) : Set Nat :=
    AttainableCardinalities (AffineRank (F := F))
      (fun _ x => IsProfileUnion L {h | h = profile} x) t
  have affine_bdd (t : Nat) (profile : Fin s → Nat) :
      BddAbove (affineExact t profile) := by
    refine ⟨ProfileBoxSum L t profile, ?_⟩
    intro q hq
    rcases hq with ⟨D, hDrank, hDprofile, hDcard⟩
    have hprofileD : ∀ x ∈ D.columns, IsProfile L profile x := by
      intro x hx
      rcases hDprofile x hx with ⟨h, hh, hhx⟩
      change h = profile at hh
      simpa [hh] using hhx
    calc
      q = D.columns.card := hDcard.symm
      _ ≤ ProfileExtremal L t {h | h = profile} :=
        ExactProfileCardinalityLe L t profile D
          ((AffineRankSandwich D).1.trans hDrank) hprofileD
      _ ≤ ProfileBoxSum L t profile :=
        (CIdealBound (ZMod 2) hs L t 0 profile).2.1
  have affine_mem_le (t : Nat) (profile : Fin s → Nat)
      (q : Nat) (hq : q ∈ affineExact t profile) :
      q ≤ AffineProfileExtremal L t {h | h = profile} := by
    unfold AffineProfileExtremal
    exact le_csSup (affine_bdd t profile) hq
  have affine_mono {q : Nat}
      {A B : Finset (Fin q → F)} (hAB : A ⊆ B) :
      AffineRank ({ rowCount := q, columns := A } : VectorFamily F) ≤
        AffineRank ({ rowCount := q, columns := B } : VectorFamily F) := by
    dsimp [AffineRank]
    apply Submodule.finrank_mono
    apply Submodule.span_mono
    rintro y ⟨x, hx, rfl⟩
    exact ⟨x, hAB hx, rfl⟩
  have full_mem (profile : Fin s → Nat) {q : Nat}
      {x : Fin q → F} (hx : IsProfile L profile x) :
      x ∈ (FullProfileFamily L q profile).columns := by
    change x ∈
      (Fintype.piFinset fun _ : Fin q =>
        insert 0 (Finset.univ.biUnion fun i => L.labels i)).filter
          (fun z => IsProfile L profile z)
    rw [Finset.mem_filter]
    refine ⟨?_, hx⟩
    rw [Fintype.mem_piFinset]
    intro j
    rcases hx.2 j with hx0 | ⟨i, hi⟩
    · simp [hx0]
    · simp
      exact Or.inr ⟨i, hi⟩
  have card_le_base_of_support
      (D : VectorFamily F) (profile : Fin s → Nat) (q : Nat)
      (hDprofile : ∀ x ∈ D.columns, IsProfile L profile x)
      (hsupport : (SupportRows D).card = q) :
      D.columns.card ≤ ProfileBaseCount L q profile := by
    have hsupport_type_card :
        Fintype.card {p : Fin D.rowCount // p ∈ SupportRows D} = q := by
      simpa using hsupport
    let e :
        {p : Fin D.rowCount // p ∈ SupportRows D} ≃ Fin q :=
      (Fintype.equivFin
        {p : Fin D.rowCount // p ∈ SupportRows D}).trans
          (Equiv.cast (congrArg Fin hsupport_type_card))
    let restrict :
        (Fin D.rowCount → F) → (Fin q → F) :=
      fun z j => z (e.symm j).1
    have hzero_off (z : Fin D.rowCount → F) (hzD : z ∈ D.columns)
        (p : Fin D.rowCount) (hp : p ∉ SupportRows D) : z p = 0 := by
      by_contra hzp
      apply hp
      simp only [SupportRows, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨z, hzD, hzp⟩
    have hinj :
        Set.InjOn restrict (D.columns : Set (Fin D.rowCount → F)) := by
      intro z hzD w hwD hzw
      funext p
      by_cases hp : p ∈ SupportRows D
      · have hcoord := congrFun hzw (e ⟨p, hp⟩)
        simpa [restrict] using hcoord
      · rw [hzero_off z hzD p hp, hzero_off w hwD p hp]
    have hrestrict_profile (z : Fin D.rowCount → F) (hzD : z ∈ D.columns) :
        IsProfile L profile (restrict z) := by
      constructor
      · intro i
        have hcount :
            (Finset.univ.filter
                (fun j : Fin q => restrict z j ∈ L.labels i)).card =
              (Finset.univ.filter
                (fun p : Fin D.rowCount => z p ∈ L.labels i)).card := by
          refine Finset.card_bij (fun j _ => (e.symm j).1) ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_filter] at hj ⊢
            exact ⟨Finset.mem_univ _, hj.2⟩
          · intro j₁ _ j₂ _ heq
            have hsub : e.symm j₁ = e.symm j₂ := Subtype.ext heq
            exact e.symm.injective hsub
          · intro p hp
            rw [Finset.mem_filter] at hp
            have hpne : z p ≠ 0 := by
              intro hz
              exact L.zero_not_mem i (hz ▸ hp.2)
            have hpSupport : p ∈ SupportRows D := by
              simp only [SupportRows, Finset.mem_filter, Finset.mem_univ,
                true_and]
              exact ⟨z, hzD, hpne⟩
            refine ⟨e ⟨p, hpSupport⟩, ?_, ?_⟩
            · rw [Finset.mem_filter]
              exact
                ⟨Finset.mem_univ _, by simpa [restrict] using hp.2⟩
            · simp
        rw [hcount]
        exact (hDprofile z hzD).1 i
      · intro j
        exact (hDprofile z hzD).2 (e.symm j).1
    have hsubset :
        D.columns.image restrict ⊆
          (FullProfileFamily L q profile).columns := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨z, hzD, rfl⟩
      exact full_mem profile (hrestrict_profile z hzD)
    calc
      D.columns.card = (D.columns.image restrict).card :=
        (Finset.card_image_of_injOn hinj).symm
      _ ≤ (FullProfileFamily L q profile).columns.card :=
        Finset.card_le_card hsubset
      _ = ProfileBaseCount L q profile := by
        simpa [ProfileBaseCount] using
          (FullProfileConstruction L q profile).1
  have hCnonempty : C.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hextremal
    have hErpos : 0 < E := lt_of_lt_of_le
      (base_pos k r (by dsimp [m] at hmle ⊢; omega)) hbase_le_E
    have hEzero : E = 0 := by
      simpa [E] using hextremal.symm
    omega
  have hnot_all :
      ¬(∀ p ∈
          SupportRows
            ({ rowCount := n + 1, columns := C } : VectorFamily F),
          ∀ x ∈ C, x p ≠ 0) := by
    intro hall
    obtain ⟨x, hxC⟩ := hCnonempty
    let D : VectorFamily F :=
      { rowCount := n + 1
        columns := C }
    have hsupport_eq :
        SupportRows D = Finset.univ.filter (fun p => x p ≠ 0) := by
      ext p
      constructor
      · intro hp
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ p, hall p hp x hxC⟩
      · intro hp
        rw [Finset.mem_filter] at hp
        simp only [D, SupportRows, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨x, hxC, hp.2⟩
    have hnonzero_card :
        (Finset.univ.filter (fun p => x p ≠ 0)).card = m := by
      have hpoint (p : Fin (n + 1)) :
          (if x p ≠ 0 then 1 else 0) =
            ∑ i, if x p ∈ L.labels i then 1 else 0 := by
        rcases (hprofile x hxC).2 p with hx0 | ⟨i, hi⟩
        · simp [hx0, L.zero_not_mem]
        · have hxne : x p ≠ 0 := by
            intro hx0
            exact L.zero_not_mem i (hx0 ▸ hi)
          rw [if_pos hxne]
          symm
          calc
            (∑ j, if x p ∈ L.labels j then 1 else 0) =
                (if x p ∈ L.labels i then 1 else 0) := by
              apply Finset.sum_eq_single i
              · intro j _ hji
                have hnot : x p ∉ L.labels j := by
                  intro hj
                  exact Finset.disjoint_left.mp
                    (L.pairwise_disjoint hji) hj hi
                simp [hnot]
              · simp
            _ = 1 := by simp [hi]
      calc
        (Finset.univ.filter (fun p => x p ≠ 0)).card =
            ∑ p, if x p ≠ 0 then 1 else 0 := by
          rw [← Finset.sum_filter]
          simp
        _ = ∑ p, ∑ i, if x p ∈ L.labels i then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro p _
          exact hpoint p
        _ = ∑ i, ∑ p, if x p ∈ L.labels i then 1 else 0 := by
          rw [Finset.sum_comm]
        _ = m := by
          dsimp [m]
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_filter]
          simpa using (hprofile x hxC).1 i
    have hsupport_card : (SupportRows D).card = m := by
      rw [hsupport_eq, hnonzero_card]
    have hCle : C.card ≤ ProfileBaseCount L m k :=
      card_le_base_of_support D k m (by simpa [D] using hprofile)
        hsupport_card
    have hm_rpred : m ≤ r - 1 := by omega
    have hstrict :
        ProfileBaseCount L (r - 1) k < ProfileBaseCount L r k := by
      have hs := base_strict k (r - 1) hmpos (by omega)
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ r)] using hs
    have : C.card < E := by
      calc
        C.card ≤ ProfileBaseCount L m k := hCle
        _ ≤ ProfileBaseCount L (r - 1) k := base_mono k hm_rpred
        _ < ProfileBaseCount L r k := hstrict
        _ ≤ E := hbase_le_E
    simpa [E, hextremal] using this
  push_neg at hnot_all
  obtain ⟨p, hpSupport, xzero, hxzeroC, hxzero⟩ := hnot_all
  obtain ⟨xnonzero, hxnonzeroC, hxnonzero⟩ : ∃ x ∈ C, x p ≠ 0 := by
    simpa [SupportRows] using hpSupport
  have hzeroSlice : (CoordinateSlice C p 0).Nonempty := by
    refine ⟨xzero, ?_⟩
    simp [CoordinateSlice, hxzeroC, hxzero]
  have hnonzeroSlice :
      (CoordinateSlice C p (xnonzero p)).Nonempty := by
    refine ⟨xnonzero, ?_⟩
    simp [CoordinateSlice, hxnonzeroC]
  rcases ProfileSliceDecomposition L k C p hprofile with
    ⟨hpartition, hzeroProfile, hactiveProfile⟩
  have hzeroRank :
      AffineRank (DeleteCoordinate (CoordinateSlice C p 0) p) ≤
        r - 1 + AffineProfileShift L := by
    have hpivot :=
      ProfileSliceRankBound C p 0 (xnonzero p)
        (Ne.symm hxnonzero) hnonzeroSlice
    have hle := hpivot.trans hrank
    omega
  have hactiveRank (i : Fin s) (a : F) (ha : a ∈ L.labels i) :
      AffineRank (DeleteCoordinate (CoordinateSlice C p a) p) ≤
        r - 1 + AffineProfileShift L := by
    have hane : a ≠ 0 := by
      intro ha0
      exact L.zero_not_mem i (ha0 ▸ ha)
    have hpivot :=
      ProfileSliceRankBound C p a 0 hane hzeroSlice
    have hle := hpivot.trans hrank
    omega
  have hzeroCard :
      (CoordinateSlice C p 0).card ≤ Eprev := by
    rw [← (FixedCoordinateSliceDeletion C p 0).1]
    apply affine_mem_le (r - 1 + AffineProfileShift L) k
    refine
      ⟨DeleteCoordinate (CoordinateSlice C p 0) p, hzeroRank, ?_, rfl⟩
    intro z hz
    exact ⟨k, rfl, hzeroProfile z hz⟩
  have hactiveCard (i : Fin s) (hi : 0 < k i)
      (a : F) (ha : a ∈ L.labels i) :
      (CoordinateSlice C p a).card ≤
        ProfileBaseCount L (r - 1) (ProfileDecrement k i) := by
    rw [← hdecrement_r1 i hi,
      ← (FixedCoordinateSliceDeletion C p a).1]
    apply affine_mem_le
      (r - 1 + AffineProfileShift L) (ProfileDecrement k i)
    refine
      ⟨DeleteCoordinate (CoordinateSlice C p a) p,
        hactiveRank i a ha, ?_, rfl⟩
    intro z hz
    exact
      ⟨ProfileDecrement k i, rfl, hactiveProfile i hi a ha z hz⟩
  have hinactiveSlice (i : Fin s) (hi : ¬0 < k i)
      (a : F) (ha : a ∈ L.labels i) :
      CoordinateSlice C p a = ∅ := by
    apply Finset.not_nonempty_iff_eq_empty.mp
    intro hslice
    obtain ⟨z, hzslice⟩ := hslice
    have hzC : z ∈ C := (Finset.mem_filter.mp hzslice).1
    have hzp : z p = a := (Finset.mem_filter.mp hzslice).2
    have hpMem :
        p ∈ Finset.univ.filter (fun q => z q ∈ L.labels i) := by
      simp [hzp, ha]
    have hpos :
        0 < (Finset.univ.filter
          (fun q => z q ∈ L.labels i)).card :=
      Finset.card_pos.mpr ⟨p, hpMem⟩
    rw [(hprofile z hzC).1 i] at hpos
    exact hi hpos
  have houter_le (i : Fin s) :
      (∑ a ∈ L.labels i, (CoordinateSlice C p a).card) ≤
        if 0 < k i then
          (L.labels i).card *
            ProfileBaseCount L (r - 1) (ProfileDecrement k i)
        else 0 := by
    by_cases hi : 0 < k i
    · rw [if_pos hi]
      calc
        (∑ a ∈ L.labels i, (CoordinateSlice C p a).card) ≤
            ∑ _a ∈ L.labels i,
              ProfileBaseCount L (r - 1) (ProfileDecrement k i) := by
          apply Finset.sum_le_sum
          intro a ha
          exact hactiveCard i hi a ha
        _ =
            (L.labels i).card *
              ProfileBaseCount L (r - 1) (ProfileDecrement k i) := by
          simp
    · rw [if_neg hi]
      exact le_of_eq (Finset.sum_eq_zero (fun a ha => by
        simp [hinactiveSlice i hi a ha]))
  have hallSlicesLe :
      (∑ i, ∑ a ∈ L.labels i, (CoordinateSlice C p a).card) ≤ S := by
    calc
      (∑ i, ∑ a ∈ L.labels i, (CoordinateSlice C p a).card) ≤
          ∑ i,
            if 0 < k i then
              (L.labels i).card *
                ProfileBaseCount L (r - 1) (ProfileDecrement k i)
            else 0 := by
        apply Finset.sum_le_sum
        intro i _
        exact houter_le i
      _ = S := by
        rw [← Finset.sum_filter]
  have hzeroCardEq :
      (CoordinateSlice C p 0).card = Eprev := by
    have hCeq : C.card = Eprev + S := by
      rw [hextremal]
      exact hglobal
    omega
  have hallSlicesEq :
      (∑ i, ∑ a ∈ L.labels i, (CoordinateSlice C p a).card) = S := by
    have hCeq : C.card = Eprev + S := by
      rw [hextremal]
      exact hglobal
    omega
  have houter_eq (i : Fin s) :
      (∑ a ∈ L.labels i, (CoordinateSlice C p a).card) =
        if 0 < k i then
          (L.labels i).card *
            ProfileBaseCount L (r - 1) (ProfileDecrement k i)
        else 0 := by
    apply
      ((Finset.sum_eq_sum_iff_of_le
        (fun j (_hj : j ∈ Finset.univ) => houter_le j)).mp ?_) i
      (Finset.mem_univ i)
    rw [hallSlicesEq]
    symm
    change
      (∑ j,
        if 0 < k j then
          (L.labels j).card *
            ProfileBaseCount L (r - 1) (ProfileDecrement k j)
        else 0) = S
    rw [← Finset.sum_filter]
  have hactiveCardEq (i : Fin s) (hi : 0 < k i)
      (a : F) (ha : a ∈ L.labels i) :
      (CoordinateSlice C p a).card =
        ProfileBaseCount L (r - 1) (ProfileDecrement k i) := by
    have hsum_i :
        (∑ b ∈ L.labels i, (CoordinateSlice C p b).card) =
          ∑ _b ∈ L.labels i,
            ProfileBaseCount L (r - 1) (ProfileDecrement k i) := by
      rw [houter_eq i, if_pos hi]
      simp
    exact
      ((Finset.sum_eq_sum_iff_of_le
        (fun b hb => hactiveCard i hi b hb)).mp hsum_i) a ha
  have hactiveSupportCard (i : Fin s) (hi : 0 < k i)
      (a : F) (ha : a ∈ L.labels i) :
      (SupportRows
        (DeleteCoordinate (CoordinateSlice C p a) p)).card = r - 1 := by
    apply (hinduction i hi).2.2
    · exact hactiveRank i a ha
    · exact hactiveProfile i hi a ha
    · rw [(FixedCoordinateSliceDeletion C p a).1]
      exact hactiveCardEq i hi a ha
  have nonzero_card_of_profile (profile : Fin s → Nat) {q : Nat}
      (x : Fin q → F) (hx : IsProfile L profile x) :
      (Finset.univ.filter (fun j => x j ≠ 0)).card =
        ∑ i, profile i := by
    have hpoint (j : Fin q) :
        (if x j ≠ 0 then 1 else 0) =
          ∑ i, if x j ∈ L.labels i then 1 else 0 := by
      rcases hx.2 j with hx0 | ⟨i, hi⟩
      · simp [hx0, L.zero_not_mem]
      · have hxne : x j ≠ 0 := by
          intro hx0
          exact L.zero_not_mem i (hx0 ▸ hi)
        rw [if_pos hxne]
        symm
        calc
          (∑ t, if x j ∈ L.labels t then 1 else 0) =
              (if x j ∈ L.labels i then 1 else 0) := by
            apply Finset.sum_eq_single i
            · intro t _ hti
              have hnot : x j ∉ L.labels t := by
                intro ht
                exact Finset.disjoint_left.mp
                  (L.pairwise_disjoint hti) ht hi
              simp [hnot]
            · simp
          _ = 1 := by simp [hi]
    calc
      (Finset.univ.filter (fun j => x j ≠ 0)).card =
          ∑ j, if x j ≠ 0 then 1 else 0 := by
        rw [← Finset.sum_filter]
        simp
      _ = ∑ j, ∑ i, if x j ∈ L.labels i then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        exact hpoint j
      _ = ∑ i, ∑ j, if x j ∈ L.labels i then 1 else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ i, profile i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_filter]
        simpa using hx.1 i
  have zero_column_at_support
      (D : VectorFamily F) (profile : Fin s → Nat) (q : Nat)
      (hDprofile : ∀ x ∈ D.columns, IsProfile L profile x)
      (hsupport : (SupportRows D).card = q)
      (hDcard : D.columns.card = ProfileBaseCount L q profile)
      (hweightq : ∑ i, profile i < q)
      (t : Fin D.rowCount) (ht : t ∈ SupportRows D) :
      ∃ z ∈ D.columns, z t = 0 := by
    have hsupport_type_card :
        Fintype.card {j : Fin D.rowCount // j ∈ SupportRows D} = q := by
      simpa using hsupport
    let e :
        {j : Fin D.rowCount // j ∈ SupportRows D} ≃ Fin q :=
      (Fintype.equivFin
        {j : Fin D.rowCount // j ∈ SupportRows D}).trans
          (Equiv.cast (congrArg Fin hsupport_type_card))
    let restrict :
        (Fin D.rowCount → F) → (Fin q → F) :=
      fun z j => z (e.symm j).1
    have hzero_off (z : Fin D.rowCount → F) (hzD : z ∈ D.columns)
        (j : Fin D.rowCount) (hj : j ∉ SupportRows D) : z j = 0 := by
      by_contra hzj
      apply hj
      simp only [SupportRows, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨z, hzD, hzj⟩
    have hinj :
        Set.InjOn restrict (D.columns : Set (Fin D.rowCount → F)) := by
      intro z hzD w hwD hzw
      funext j
      by_cases hj : j ∈ SupportRows D
      · have hcoord := congrFun hzw (e ⟨j, hj⟩)
        simpa [restrict] using hcoord
      · rw [hzero_off z hzD j hj, hzero_off w hwD j hj]
    have hrestrict_profile (z : Fin D.rowCount → F) (hzD : z ∈ D.columns) :
        IsProfile L profile (restrict z) := by
      constructor
      · intro i
        have hcount :
            (Finset.univ.filter
                (fun j : Fin q => restrict z j ∈ L.labels i)).card =
              (Finset.univ.filter
                (fun j : Fin D.rowCount => z j ∈ L.labels i)).card := by
          refine Finset.card_bij (fun j _ => (e.symm j).1) ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_filter] at hj ⊢
            exact ⟨Finset.mem_univ _, hj.2⟩
          · intro j₁ _ j₂ _ heq
            have hsub : e.symm j₁ = e.symm j₂ := Subtype.ext heq
            exact e.symm.injective hsub
          · intro j hj
            rw [Finset.mem_filter] at hj
            have hjne : z j ≠ 0 := by
              intro hz
              exact L.zero_not_mem i (hz ▸ hj.2)
            have hjSupport : j ∈ SupportRows D := by
              simp only [SupportRows, Finset.mem_filter, Finset.mem_univ,
                true_and]
              exact ⟨z, hzD, hjne⟩
            refine ⟨e ⟨j, hjSupport⟩, ?_, ?_⟩
            · rw [Finset.mem_filter]
              exact
                ⟨Finset.mem_univ _, by simpa [restrict] using hj.2⟩
            · simp
        rw [hcount]
        exact (hDprofile z hzD).1 i
      · intro j
        exact (hDprofile z hzD).2 (e.symm j).1
    have hsubset :
        D.columns.image restrict ⊆
          (FullProfileFamily L q profile).columns := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨z, hzD, rfl⟩
      exact full_mem profile (hrestrict_profile z hzD)
    have himage_card :
        (D.columns.image restrict).card =
          (FullProfileFamily L q profile).columns.card := by
      calc
        (D.columns.image restrict).card = D.columns.card :=
          Finset.card_image_of_injOn hinj
        _ = ProfileBaseCount L q profile := hDcard
        _ = (FullProfileFamily L q profile).columns.card := by
          simpa [ProfileBaseCount] using
            (FullProfileConstruction L q profile).1.symm
    have himage_full :
        D.columns.image restrict =
          (FullProfileFamily L q profile).columns :=
      Finset.eq_of_subset_of_card_le hsubset (le_of_eq himage_card.symm)
    obtain ⟨z, hzD, hzt⟩ : ∃ z ∈ D.columns, z t ≠ 0 := by
      simpa [SupportRows] using ht
    let jt : Fin q := e ⟨t, ht⟩
    have hrestrict_t : restrict z jt = z t := by
      simp [restrict, jt]
    have hjzero : ∃ j : Fin q, restrict z j = 0 := by
      by_contra h
      push_neg at h
      have hfilter :
          Finset.univ.filter (fun j : Fin q => restrict z j ≠ 0) =
            Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro j
        simp [h j]
      have hcard :=
        nonzero_card_of_profile profile (restrict z)
          (hrestrict_profile z hzD)
      rw [hfilter, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    obtain ⟨jzero, hjzero⟩ := hjzero
    have hjne : jt ≠ jzero := by
      intro hj
      have : z t = 0 := by
        rw [← hrestrict_t, hj, hjzero]
      exact hzt this
    let swap : Fin q ≃ Fin q := Equiv.swap jt jzero
    let y : Fin q → F := fun j => restrict z (swap j)
    have hyprofile : IsProfile L profile y := by
      constructor
      · intro i
        rw [← (hrestrict_profile z hzD).1 i]
        refine Finset.card_bij (fun j _ => swap j) ?_ ?_ ?_
        · intro j hj
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and, y]
            using hj
        · intro j₁ _ j₂ _ heq
          exact swap.injective heq
        · intro j hj
          refine ⟨swap.symm j, ?_, swap.apply_symm_apply j⟩
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and, y,
            swap.apply_symm_apply] using hj
      · intro j
        exact (hrestrict_profile z hzD).2 (swap j)
    have hyfull : y ∈ (FullProfileFamily L q profile).columns :=
      full_mem profile hyprofile
    have hyimage : y ∈ D.columns.image restrict := by
      rw [himage_full]
      exact hyfull
    rcases Finset.mem_image.mp hyimage with ⟨v, hvD, hv⟩
    refine ⟨v, hvD, ?_⟩
    have hyjt : y jt = 0 := by
      simp [y, swap, Equiv.swap_apply_left, hjzero]
    have hcoord := congrFun hv jt
    rw [hyjt] at hcoord
    simpa [restrict, jt] using hcoord
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin s, 0 < k i := by
    by_contra h
    push_neg at h
    have hz : ∀ i, k i = 0 :=
      fun i => Nat.eq_zero_of_le_zero (h i)
    simp [hz] at hweight
  let a₀ : F := (L.nonempty i₀).choose
  have ha₀ : a₀ ∈ L.labels i₀ := (L.nonempty i₀).choose_spec
  let S₀ : Finset (Fin n) :=
    SupportRows (DeleteCoordinate (CoordinateSlice C p a₀) p)
  have hS₀card : S₀.card = r - 1 := by
    exact hactiveSupportCard i₀ hi₀ a₀ ha₀
  have hcommonSupport (i : Fin s) (hi : 0 < k i)
      (a : F) (ha : a ∈ L.labels i) :
      SupportRows (DeleteCoordinate (CoordinateSlice C p a) p) = S₀ := by
    let Da := DeleteCoordinate (CoordinateSlice C p a) p
    let D₀ := DeleteCoordinate (CoordinateSlice C p a₀) p
    by_contra hne
    have hcarda : (SupportRows Da).card = r - 1 :=
      hactiveSupportCard i hi a ha
    have hcard₀ : (SupportRows D₀).card = r - 1 := hS₀card
    have hnsubset : ¬SupportRows D₀ ⊆ SupportRows Da := by
      intro hsub
      have heq : SupportRows D₀ = SupportRows Da :=
        Finset.eq_of_subset_of_card_le hsub
          (le_of_eq (hcarda.trans hcard₀.symm))
      apply hne
      simpa [S₀, D₀] using heq.symm
    obtain ⟨t, ht₀, hta⟩ : ∃ t ∈ SupportRows D₀, t ∉ SupportRows Da := by
      simpa only [Finset.not_subset] using hnsubset
    change Fin n at t
    have hprof₀ :
        ∀ x ∈ D₀.columns, IsProfile L (ProfileDecrement k i₀) x :=
      hactiveProfile i₀ hi₀ a₀ ha₀
    have hcardD₀ :
        D₀.columns.card =
          ProfileBaseCount L (r - 1) (ProfileDecrement k i₀) := by
      rw [(FixedCoordinateSliceDeletion C p a₀).1]
      exact hactiveCardEq i₀ hi₀ a₀ ha₀
    have hdecweight₀ :
        ∑ j, ProfileDecrement k i₀ j < r - 1 := by
      rw [decrement_sum k i₀ hi₀]
      omega
    obtain ⟨v', hv'D₀, hv't⟩ :=
      zero_column_at_support D₀ (ProfileDecrement k i₀) (r - 1)
        hprof₀ hcard₀ hcardD₀ hdecweight₀ t ht₀
    obtain ⟨u', hu'D₀, hu't⟩ : ∃ u' ∈ D₀.columns, u' t ≠ 0 := by
      simpa [SupportRows] using ht₀
    rcases Finset.mem_image.mp hv'D₀ with ⟨v, hvSlice, hvdel⟩
    rcases Finset.mem_image.mp hu'D₀ with ⟨u, huSlice, hudel⟩
    have hvC : v ∈ C := (Finset.mem_filter.mp hvSlice).1
    have huC : u ∈ C := (Finset.mem_filter.mp huSlice).1
    have hvp : v p = a₀ := (Finset.mem_filter.mp hvSlice).2
    have hup : u p = a₀ := (Finset.mem_filter.mp huSlice).2
    have hane : a ≠ a₀ := by
      intro haa
      subst a
      exact hne rfl
    have hconstp :
        ∀ x ∈ CoordinateSlice C p a, x p = a := by
      intro x hx
      exact (Finset.mem_filter.mp hx).2
    have hpivot1 :=
      AffineRankPivot (CoordinateSlice C p a) p a a₀ v
        hconstp hvp hane
    let qrow : Fin (n + 1) := p.succAbove t
    have hzeroDa (x : Fin (n + 1) → F)
        (hx : x ∈ CoordinateSlice C p a) : x qrow = 0 := by
      by_contra hxne
      apply hta
      change t ∈
        Finset.univ.filter
          (fun j : Fin n => ∃ y ∈ Da.columns, y j ≠ 0)
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, p.removeNth x, ?_, ?_⟩
      · exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
      · simpa [qrow, Fin.removeNth_apply] using hxne
    have hvt : v qrow = 0 := by
      have hcoord := congrFun hvdel t
      simpa [qrow, Fin.removeNth_apply, hv't] using hcoord
    have hut : u qrow ≠ 0 := by
      have hcoord := congrFun hudel t
      intro hu0
      apply hu't
      rw [← hcoord]
      simpa [qrow, Fin.removeNth_apply] using hu0
    have hconstq :
        ∀ x ∈ insert v (CoordinateSlice C p a), x qrow = 0 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hvt
      · exact hzeroDa x hx
    have hpivot2 :=
      AffineRankPivot (insert v (CoordinateSlice C p a)) qrow 0
        (u qrow) u hconstq rfl (Ne.symm hut)
    have hinsert_subset :
        insert u (insert v (CoordinateSlice C p a)) ⊆ C := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact huC
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hvC
        · exact (Finset.mem_filter.mp hx).1
    have hrank_two :
        AffineRank Da + 2 ≤
          AffineRank
            ({ rowCount := n + 1, columns := C } : VectorFamily F) := by
      rw [(FixedCoordinateSliceDeletion C p a).2]
      calc
        AffineRank
              ({ rowCount := n + 1, columns := CoordinateSlice C p a } :
                VectorFamily F) + 2 =
            (AffineRank
                ({ rowCount := n + 1, columns := CoordinateSlice C p a } :
                  VectorFamily F) + 1) + 1 := by omega
        _ =
            AffineRank
                ({ rowCount := n + 1, columns :=
                    insert v (CoordinateSlice C p a) } : VectorFamily F) +
              1 := by
              rw [hpivot1]
        _ =
            AffineRank
              ({ rowCount := n + 1, columns :=
                  insert u (insert v (CoordinateSlice C p a)) } :
                VectorFamily F) := hpivot2.symm
        _ ≤
            AffineRank
              ({ rowCount := n + 1, columns := C } : VectorFamily F) :=
          affine_mono hinsert_subset
    have hDaRank :
        AffineRank Da ≤ r - 2 + AffineProfileShift L := by
      have := hrank_two.trans hrank
      omega
    have hDaCardLe :
        Da.columns.card ≤
          AffineProfileExtremal L
            (r - 2 + AffineProfileShift L)
            {h | h = ProfileDecrement k i} := by
      apply affine_mem_le
        (r - 2 + AffineProfileShift L) (ProfileDecrement k i)
      refine ⟨Da, hDaRank, ?_, rfl⟩
      intro z hz
      exact ⟨ProfileDecrement k i, rfl,
        hactiveProfile i hi a ha z hz⟩
    have hdecpos : 0 < ∑ j, ProfileDecrement k i j := by
      rw [decrement_sum k i hi]
      omega
    have hdec_le : ∑ j, ProfileDecrement k i j ≤ r - 1 := by
      rw [decrement_sum k i hi]
      omega
    have hstrictdec :
        ProfileBaseCount L (r - 2) (ProfileDecrement k i) <
          ProfileBaseCount L (r - 1) (ProfileDecrement k i) := by
      have hsdec :=
        base_strict (ProfileDecrement k i) (r - 2) hdecpos (by omega)
      have hrsub : r - 2 + 1 = r - 1 := by omega
      simpa only [hrsub] using hsdec
    have hDaCardEq :
        Da.columns.card =
          ProfileBaseCount L (r - 1) (ProfileDecrement k i) := by
      rw [(FixedCoordinateSliceDeletion C p a).1]
      exact hactiveCardEq i hi a ha
    have hdecExt := (hinduction i hi).2.1
    rw [hdecExt] at hDaCardLe
    omega
  have multinomial_transfer {α : Type} [Fintype α] [DecidableEq α]
      (f : α → Nat) (a b : α) (hab : a ≠ b) (ha : 0 < f a) :
      let g := Function.update
        (Function.update f a (f a - 1)) b (f b + 1)
      Nat.multinomial Finset.univ g * (f b + 1) =
        Nat.multinomial Finset.univ f * f a := by
    dsimp
    let g := Function.update
      (Function.update f a (f a - 1)) b (f b + 1)
    let rest := (Finset.univ.erase a).erase b
    have hga : g a = f a - 1 := by
      simp [g, Function.update, hab]
    have hgb : g b = f b + 1 := by
      simp [g]
    have hgother (x : α) (hxa : x ≠ a) (hxb : x ≠ b) :
        g x = f x := by
      simp [g, Function.update, hxa, hxb]
    have hprod_f :
        (∏ x, Nat.factorial (f x)) =
          Nat.factorial (f a) * Nat.factorial (f b) *
            ∏ x ∈ rest, Nat.factorial (f x) := by
      rw [Finset.prod_eq_mul_prod_diff_singleton_of_mem
        (Finset.mem_univ a)]
      rw [Finset.prod_eq_mul_prod_diff_singleton_of_mem
        (show b ∈ Finset.univ \ {a} by simp [Ne.symm hab])]
      simp only [Finset.sdiff_singleton_eq_erase]
      dsimp [rest]
      ring
    have hprod_g :
        (∏ x, Nat.factorial (g x)) =
          Nat.factorial (f a - 1) * Nat.factorial (f b + 1) *
            ∏ x ∈ rest, Nat.factorial (f x) := by
      rw [Finset.prod_eq_mul_prod_diff_singleton_of_mem
        (Finset.mem_univ a)]
      rw [Finset.prod_eq_mul_prod_diff_singleton_of_mem
        (show b ∈ Finset.univ \ {a} by simp [Ne.symm hab])]
      rw [hga, hgb]
      simp only [Finset.sdiff_singleton_eq_erase]
      have hrest :
          (∏ x ∈ (Finset.univ.erase a).erase b,
            Nat.factorial (g x)) =
          ∏ x ∈ (Finset.univ.erase a).erase b,
            Nat.factorial (f x) := by
        apply Finset.prod_congr rfl
        intro x hx
        rw [hgother x]
        · exact (Finset.mem_erase.mp
            (Finset.mem_erase.mp hx).2).1
        · exact (Finset.mem_erase.mp hx).1
      rw [hrest]
      dsimp [rest]
      ring
    have hsum_f_g : (∑ x, g x) = ∑ x, f x := by
      have hsum_f :
          (∑ x, f x) = f a + f b + ∑ x ∈ rest, f x := by
        rw [Finset.sum_eq_add_sum_diff_singleton_of_mem
          (Finset.mem_univ a)]
        rw [Finset.sum_eq_add_sum_diff_singleton_of_mem
          (show b ∈ Finset.univ \ {a} by simp [Ne.symm hab])]
        simp only [Finset.sdiff_singleton_eq_erase]
        dsimp [rest]
        omega
      have hsum_g :
          (∑ x, g x) =
            (f a - 1) + (f b + 1) + ∑ x ∈ rest, f x := by
        rw [Finset.sum_eq_add_sum_diff_singleton_of_mem
          (Finset.mem_univ a)]
        rw [Finset.sum_eq_add_sum_diff_singleton_of_mem
          (show b ∈ Finset.univ \ {a} by simp [Ne.symm hab])]
        rw [hga, hgb]
        simp only [Finset.sdiff_singleton_eq_erase]
        have hrest :
            (∑ x ∈ (Finset.univ.erase a).erase b, g x) =
              ∑ x ∈ (Finset.univ.erase a).erase b, f x := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [hgother x]
          · exact (Finset.mem_erase.mp
              (Finset.mem_erase.mp hx).2).1
          · exact (Finset.mem_erase.mp hx).1
        rw [hrest]
        dsimp [rest]
        omega
      rw [hsum_g, hsum_f]
      omega
    have hdenom :
        (∏ x, Nat.factorial (g x)) * f a =
          (∏ x, Nat.factorial (f x)) * (f b + 1) := by
      rw [hprod_f, hprod_g]
      have hfacta :
          Nat.factorial (f a) =
            f a * Nat.factorial (f a - 1) :=
        (Nat.mul_factorial_pred (Nat.ne_of_gt ha)).symm
      have hfactb :
          Nat.factorial (f b + 1) =
            (f b + 1) * Nat.factorial (f b) :=
        Nat.factorial_succ (f b)
      rw [hfacta, hfactb]
      ring
    have hspec_g := Nat.multinomial_spec Finset.univ g
    have hspec_f := Nat.multinomial_spec Finset.univ f
    apply Nat.eq_of_mul_eq_mul_left
      (show 0 < ∏ x, Nat.factorial (g x) from
        Finset.prod_pos fun _ _ => Nat.factorial_pos _)
    calc
      (∏ x, Nat.factorial (g x)) *
            (Nat.multinomial Finset.univ g * (f b + 1)) =
          ((∏ x, Nat.factorial (g x)) *
            Nat.multinomial Finset.univ g) * (f b + 1) := by ring
      _ = Nat.factorial (∑ x, g x) * (f b + 1) := by rw [hspec_g]
      _ = Nat.factorial (∑ x, f x) * (f b + 1) := by rw [hsum_f_g]
      _ = ((∏ x, Nat.factorial (f x)) *
            Nat.multinomial Finset.univ f) * (f b + 1) := by
          rw [hspec_f]
      _ = ((∏ x, Nat.factorial (f x)) * (f b + 1)) *
            Nat.multinomial Finset.univ f := by ring
      _ = ((∏ x, Nat.factorial (g x)) * f a) *
            Nat.multinomial Finset.univ f := by rw [hdenom]
      _ = (∏ x, Nat.factorial (g x)) *
            (Nat.multinomial Finset.univ f * f a) := by ring
  have profile_multinomial_decrement_ratio
      (profile : Fin s → Nat) (q : Nat) (i : Fin s)
      (hi : 0 < profile i) (hprofileq : ∑ j, profile j ≤ q) :
      ProfileMultinomial q (ProfileDecrement profile i) *
          (q - ∑ j, profile j + 1) =
        ProfileMultinomial q profile * profile i := by
    have hdecsum :
        ∑ j, ProfileDecrement profile i j =
          (∑ j, profile j) - 1 :=
      decrement_sum profile i hi
    have hdecq : ∑ j, ProfileDecrement profile i j ≤ q := by
      rw [hdecsum]
      omega
    have hsumpos : 0 < ∑ j, profile j := by
      have hile : profile i ≤ ∑ j, profile j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      omega
    let f : Option (Fin s) → Nat
      | none => q - ∑ j, profile j
      | some j => profile j
    let g : Option (Fin s) → Nat
      | none => q - ∑ j, ProfileDecrement profile i j
      | some j => ProfileDecrement profile i j
    have hg :
        g =
          Function.update
            (Function.update f (some i) (f (some i) - 1))
            none (f none + 1) := by
      funext z
      cases z with
      | none =>
          simp [g, f, hdecsum]
          omega
      | some j =>
          by_cases hji : j = i
          · subst j
            simp [g, f, ProfileDecrement]
          · simp [g, f, ProfileDecrement, Function.update, hji]
    have ht :=
      multinomial_transfer f (some i) none (by simp) (by simpa [f])
    rw [← hg] at ht
    unfold ProfileMultinomial
    rw [if_pos hprofileq, if_pos hdecq]
    simpa [f, g] using ht
  have label_decrement_ratio (profile : Fin s → Nat) (i : Fin s)
      (hi : 0 < profile i) :
      LabelProduct L (ProfileDecrement profile i) * (L.labels i).card =
        LabelProduct L profile := by
    unfold LabelProduct ProfileDecrement
    have hdec :=
      Finset.prod_update_of_mem (Finset.mem_univ i)
        (fun j => (L.labels j).card ^ profile j)
        ((L.labels i).card ^ (profile i - 1))
    have horig :=
      Finset.prod_update_of_mem (Finset.mem_univ i)
        (fun j => (L.labels j).card ^ profile j)
        ((L.labels i).card ^ profile i)
    rw [Function.update_eq_self] at horig
    have heq :
        (fun j =>
          (L.labels j).card ^
            Function.update profile i (profile i - 1) j) =
          Function.update
            (fun j => (L.labels j).card ^ profile j) i
            ((L.labels i).card ^ (profile i - 1)) := by
      funext j
      by_cases hji : j = i
      · subst j
        simp
      · simp [Function.update, hji]
    rw [heq, hdec, horig]
    have hpow :
        (L.labels i).card ^ profile i =
          (L.labels i).card ^ (profile i - 1) *
            (L.labels i).card := by
      conv_lhs => rw [show profile i = (profile i - 1) + 1 by omega]
      rw [pow_succ]
    rw [hpow]
    ac_rfl
  have base_decrement_lt (profile : Fin s → Nat) (q : Nat)
      (i : Fin s) (hi : 0 < profile i)
      (hprofileq : ∑ j, profile j ≤ q)
      (hgap : profile i < q - ∑ j, profile j + 1) :
      ProfileBaseCount L q (ProfileDecrement profile i) <
        ProfileBaseCount L q profile := by
    have hmulti :=
      profile_multinomial_decrement_ratio profile q i hi hprofileq
    have hlabel := label_decrement_ratio profile i hi
    have hratio :
        ProfileBaseCount L q (ProfileDecrement profile i) *
            ((L.labels i).card *
              (q - ∑ j, profile j + 1)) =
          ProfileBaseCount L q profile * profile i := by
      unfold ProfileBaseCount
      calc
        ProfileMultinomial q (ProfileDecrement profile i) *
              LabelProduct L (ProfileDecrement profile i) *
              ((L.labels i).card * (q - ∑ j, profile j + 1)) =
            (ProfileMultinomial q (ProfileDecrement profile i) *
              (q - ∑ j, profile j + 1)) *
              (LabelProduct L (ProfileDecrement profile i) *
                (L.labels i).card) := by ring
        _ = (ProfileMultinomial q profile * profile i) *
              LabelProduct L profile := by rw [hmulti, hlabel]
        _ = ProfileMultinomial q profile * LabelProduct L profile *
              profile i := by ring
    have hlabelpos : 0 < (L.labels i).card :=
      Finset.card_pos.mpr (L.nonempty i)
    have hfactor :
        profile i <
          (L.labels i).card * (q - ∑ j, profile j + 1) := by
      calc
        profile i < q - ∑ j, profile j + 1 := hgap
        _ ≤ (L.labels i).card * (q - ∑ j, profile j + 1) := by
          exact Nat.le_mul_of_pos_left _ hlabelpos
    have hdecpos :
        0 < ProfileBaseCount L q (ProfileDecrement profile i) := by
      apply base_pos
      rw [decrement_sum profile i hi]
      omega
    by_contra hnot
    have hreverse :
        ProfileBaseCount L q profile ≤
          ProfileBaseCount L q (ProfileDecrement profile i) :=
      Nat.le_of_not_gt hnot
    have hle :
        ProfileBaseCount L q profile * profile i ≤
          ProfileBaseCount L q (ProfileDecrement profile i) * profile i :=
      Nat.mul_le_mul_right _ hreverse
    have hlt :
        ProfileBaseCount L q (ProfileDecrement profile i) * profile i <
          ProfileBaseCount L q (ProfileDecrement profile i) *
            ((L.labels i).card * (q - ∑ j, profile j + 1)) :=
      Nat.mul_lt_mul_of_pos_left hfactor hdecpos
    omega
  have hzeroSupportSubset :
      SupportRows (DeleteCoordinate (CoordinateSlice C p 0) p) ⊆ S₀ := by
    let Dzero := DeleteCoordinate (CoordinateSlice C p 0) p
    by_contra hsubset
    have hnsubset : ¬SupportRows Dzero ⊆ S₀ := by
      simpa [Dzero] using hsubset
    obtain ⟨t, htZero, htS₀⟩ : ∃ t ∈ SupportRows Dzero, t ∉ S₀ := by
      simpa only [Finset.not_subset] using hnsubset
    change Fin n at t
    obtain ⟨u', hu'Dzero, hu't⟩ :
        ∃ u' ∈ Dzero.columns, u' t ≠ 0 := by
      simpa [SupportRows] using htZero
    rcases Finset.mem_image.mp hu'Dzero with ⟨u, huZero, hudel⟩
    have huC : u ∈ C := (Finset.mem_filter.mp huZero).1
    have hup : u p = 0 := (Finset.mem_filter.mp huZero).2
    let qrow : Fin (n + 1) := p.succAbove t
    have hut : u qrow ≠ 0 := by
      intro hu0
      apply hu't
      have hcoord := congrFun hudel t
      rw [← hcoord]
      simpa [qrow, Fin.removeNth_apply] using hu0
    have hzeroSliceProfile :
        ∀ x ∈ CoordinateSlice C p 0, IsProfile L k x := by
      intro x hx
      exact hprofile x (Finset.mem_filter.mp hx).1
    by_cases hsomezero :
        ∃ v ∈ CoordinateSlice C p 0, v qrow = 0
    · rcases hsomezero with ⟨v, hvZero, hvt⟩
      let Dactive := DeleteCoordinate (CoordinateSlice C p a₀) p
      have hDactiveCard :
          Dactive.columns.card =
            ProfileBaseCount L (r - 1) (ProfileDecrement k i₀) := by
        rw [(FixedCoordinateSliceDeletion C p a₀).1]
        exact hactiveCardEq i₀ hi₀ a₀ ha₀
      have hdecpos :
          0 < ∑ j, ProfileDecrement k i₀ j := by
        rw [decrement_sum k i₀ hi₀]
        omega
      have hdec_le :
          ∑ j, ProfileDecrement k i₀ j ≤ r - 1 := by
        rw [decrement_sum k i₀ hi₀]
        omega
      have hstrictdec :
          ProfileBaseCount L (r - 2) (ProfileDecrement k i₀) <
            ProfileBaseCount L (r - 1) (ProfileDecrement k i₀) := by
        have hsdec :=
          base_strict (ProfileDecrement k i₀) (r - 2) hdecpos
            (by omega)
        have hrsub : r - 2 + 1 = r - 1 := by omega
        simpa only [hrsub] using hsdec
      have hDactiveRankLower :
          r - 1 + AffineProfileShift L ≤ AffineRank Dactive := by
        by_contra hnot
        have hlow : AffineRank Dactive ≤ r - 2 + AffineProfileShift L := by
          omega
        have hcardle :
            Dactive.columns.card ≤
              AffineProfileExtremal L
                (r - 2 + AffineProfileShift L)
                {h | h = ProfileDecrement k i₀} := by
          apply affine_mem_le
            (r - 2 + AffineProfileShift L)
            (ProfileDecrement k i₀)
          refine ⟨Dactive, hlow, ?_, rfl⟩
          intro z hz
          exact ⟨ProfileDecrement k i₀, rfl,
            hactiveProfile i₀ hi₀ a₀ ha₀ z hz⟩
        rw [(hinduction i₀ hi₀).2.1] at hcardle
        omega
      have hvC : v ∈ C := (Finset.mem_filter.mp hvZero).1
      have hvp : v p = 0 := (Finset.mem_filter.mp hvZero).2
      have ha₀ne : a₀ ≠ 0 := by
        intro ha0
        exact L.zero_not_mem i₀ (ha0 ▸ ha₀)
      have hconstp :
          ∀ x ∈ CoordinateSlice C p a₀, x p = a₀ := by
        intro x hx
        exact (Finset.mem_filter.mp hx).2
      have hpivot1 :=
        AffineRankPivot (CoordinateSlice C p a₀) p a₀ 0 v
          hconstp hvp ha₀ne
      have hzeroActive (x : Fin (n + 1) → F)
          (hx : x ∈ CoordinateSlice C p a₀) : x qrow = 0 := by
        by_contra hxne
        apply htS₀
        rw [← hcommonSupport i₀ hi₀ a₀ ha₀]
        change t ∈
          Finset.univ.filter
            (fun j : Fin n => ∃ y ∈ Dactive.columns, y j ≠ 0)
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, p.removeNth x, ?_, ?_⟩
        · exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
        · simpa [qrow, Fin.removeNth_apply] using hxne
      have hconstq :
          ∀ x ∈ insert v (CoordinateSlice C p a₀), x qrow = 0 := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hvt
        · exact hzeroActive x hx
      have hpivot2 :=
        AffineRankPivot (insert v (CoordinateSlice C p a₀)) qrow 0
          (u qrow) u hconstq rfl (Ne.symm hut)
      have hinsertSubset :
          insert u (insert v (CoordinateSlice C p a₀)) ⊆ C := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact huC
        · rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hvC
          · exact (Finset.mem_filter.mp hx).1
      have hrankTwo :
          AffineRank Dactive + 2 ≤
            AffineRank
              ({ rowCount := n + 1, columns := C } : VectorFamily F) := by
        rw [(FixedCoordinateSliceDeletion C p a₀).2]
        calc
          AffineRank
                ({ rowCount := n + 1, columns :=
                    CoordinateSlice C p a₀ } : VectorFamily F) +
                2 =
              (AffineRank
                  ({ rowCount := n + 1, columns :=
                      CoordinateSlice C p a₀ } : VectorFamily F) +
                1) + 1 := by omega
          _ =
              AffineRank
                  ({ rowCount := n + 1, columns :=
                    insert v (CoordinateSlice C p a₀) } :
                    VectorFamily F) + 1 := by rw [hpivot1]
          _ =
              AffineRank
                ({ rowCount := n + 1, columns :=
                  insert u (insert v (CoordinateSlice C p a₀)) } :
                  VectorFamily F) := hpivot2.symm
          _ ≤
              AffineRank
                ({ rowCount := n + 1, columns := C } : VectorFamily F) :=
            affine_mono hinsertSubset
      have := hrankTwo.trans hrank
      omega
    · have hallnonzero :
          ∀ v ∈ CoordinateSlice C p 0, v qrow ≠ 0 := by
        intro v hv hzero
        exact hsomezero ⟨v, hv, hzero⟩
      by_cases hconstant :
          ∃ a : F, ∀ v ∈ CoordinateSlice C p 0, v qrow = a
      · rcases hconstant with ⟨a, haConst⟩
        have hua : u qrow = a := haConst u huZero
        have hane : a ≠ 0 := by
          intro ha0
          exact hut (hua.trans ha0)
        obtain ⟨i, hai⟩ : ∃ i, a ∈ L.labels i := by
          rcases (hprofile u huC).2 qrow with hu0 | hi
          · exact (hane (hua ▸ hu0)).elim
          · simpa [hua] using hi
        have hi : 0 < k i := by
          have hmem :
              qrow ∈ Finset.univ.filter
                (fun j => u j ∈ L.labels i) := by
            simp [hua, hai]
          have hpos :
              0 < (Finset.univ.filter
                (fun j => u j ∈ L.labels i)).card :=
            Finset.card_pos.mpr ⟨qrow, hmem⟩
          rw [(hprofile u huC).1 i] at hpos
          exact hpos
        have hsliceAll :
            CoordinateSlice (CoordinateSlice C p 0) qrow a =
              CoordinateSlice C p 0 := by
          apply Finset.filter_eq_self.mpr
          intro x hx
          exact haConst x hx
        rcases
            ProfileSliceDecomposition L k (CoordinateSlice C p 0) qrow
              hzeroSliceProfile with
          ⟨_, _, hconstProfile⟩
        let Dconst :=
          DeleteCoordinate
            (CoordinateSlice (CoordinateSlice C p 0) qrow a) qrow
        have hDconstProfile :
            ∀ x ∈ Dconst.columns,
              IsProfile L (ProfileDecrement k i) x :=
          hconstProfile i hi a hai
        have hDconstRank :
            AffineRank Dconst ≤ r - 1 + AffineProfileShift L := by
          calc
            AffineRank Dconst =
                AffineRank
                  ({ rowCount := n + 1, columns :=
                      CoordinateSlice (CoordinateSlice C p 0) qrow a } :
                    VectorFamily F) :=
              (FixedCoordinateSliceDeletion
                (CoordinateSlice C p 0) qrow a).2
            _ =
                AffineRank
                  ({ rowCount := n + 1, columns :=
                      CoordinateSlice C p 0 } :
                    VectorFamily F) := by rw [hsliceAll]
            _ = AffineRank Dzero :=
              (FixedCoordinateSliceDeletion C p 0).2.symm
            _ ≤ r - 1 + AffineProfileShift L := hzeroRank
        have hDconstCard :
            Dconst.columns.card = (CoordinateSlice C p 0).card := by
          rw [(FixedCoordinateSliceDeletion
            (CoordinateSlice C p 0) qrow a).1, hsliceAll]
        have hDconstLe :
            Dconst.columns.card ≤
              AffineProfileExtremal L
                (r - 1 + AffineProfileShift L)
                {h | h = ProfileDecrement k i} := by
          apply affine_mem_le
            (r - 1 + AffineProfileShift L) (ProfileDecrement k i)
          exact ⟨Dconst, hDconstRank,
            fun z hz => ⟨ProfileDecrement k i, rfl,
              hDconstProfile z hz⟩, rfl⟩
        rw [hdecrement_r1 i hi] at hDconstLe
        have hsum_le : ∑ j, k j ≤ r - 1 := by omega
        have hgap :
            k i < (r - 1) - ∑ j, k j + 1 := by
          have hki_le : k i ≤ ∑ j, k j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ i)
          omega
        have hbaseDecLt :=
          base_decrement_lt k (r - 1) i hi hsum_le hgap
        omega
      · push_neg at hconstant
        rcases
            ProfileSliceDecomposition L k (CoordinateSlice C p 0) qrow
              hzeroSliceProfile with
          ⟨hpartitionT, _, hactiveProfileT⟩
        have hzeroAtT :
            CoordinateSlice (CoordinateSlice C p 0) qrow 0 = ∅ := by
          apply Finset.not_nonempty_iff_eq_empty.mp
          intro hne
          obtain ⟨v, hv⟩ := hne
          exact hallnonzero v (Finset.mem_filter.mp hv).1
            (Finset.mem_filter.mp hv).2
        have hpartRank (a : F)
            (hpart :
              (CoordinateSlice (CoordinateSlice C p 0) qrow a).Nonempty) :
            AffineRank
                (DeleteCoordinate
                  (CoordinateSlice (CoordinateSlice C p 0) qrow a)
                  qrow) ≤
              r - 2 + AffineProfileShift L := by
          obtain ⟨v, hvZero, hvne⟩ := hconstant a
          have hvPart :
              (CoordinateSlice (CoordinateSlice C p 0) qrow
                (v qrow)).Nonempty := by
            exact ⟨v, Finset.mem_filter.mpr ⟨hvZero, rfl⟩⟩
          have hpivotT :=
            ProfileSliceRankBound (CoordinateSlice C p 0) qrow a
              (v qrow) (Ne.symm hvne) hvPart
          have hpivotP :=
            ProfileSliceRankBound C p 0 (xnonzero p)
              (Ne.symm hxnonzero) hnonzeroSlice
          have hfixed := (FixedCoordinateSliceDeletion C p 0).2
          have hle := hpivotT.trans_eq hfixed.symm
          have htwo :
              AffineRank
                    (DeleteCoordinate
                      (CoordinateSlice (CoordinateSlice C p 0) qrow a)
                      qrow) + 2 ≤
                AffineRank
                  ({ rowCount := n + 1, columns := C } : VectorFamily F) := by
            omega
          have := htwo.trans hrank
          omega
        have hpartCard (i : Fin s) (hi : 0 < k i)
            (a : F) (ha : a ∈ L.labels i) :
            (CoordinateSlice (CoordinateSlice C p 0) qrow a).card ≤
              ProfileBaseCount L (r - 2) (ProfileDecrement k i) := by
          by_cases hne :
              (CoordinateSlice
                (CoordinateSlice C p 0) qrow a).Nonempty
          · rw [← (FixedCoordinateSliceDeletion
                (CoordinateSlice C p 0) qrow a).1,
              ← (hinduction i hi).2.1]
            apply affine_mem_le
              (r - 2 + AffineProfileShift L) (ProfileDecrement k i)
            refine
              ⟨DeleteCoordinate
                  (CoordinateSlice (CoordinateSlice C p 0) qrow a)
                  qrow,
                hpartRank a hne, ?_, rfl⟩
            intro z hz
            exact ⟨ProfileDecrement k i, rfl,
              hactiveProfileT i hi a ha z hz⟩
          · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
        have hinactiveT (i : Fin s) (hi : ¬0 < k i)
            (a : F) (ha : a ∈ L.labels i) :
            CoordinateSlice (CoordinateSlice C p 0) qrow a = ∅ := by
          apply Finset.not_nonempty_iff_eq_empty.mp
          intro hne
          obtain ⟨v, hv⟩ := hne
          have hvC : v ∈ C :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).1
          have hvq : v qrow = a := (Finset.mem_filter.mp hv).2
          have hmem :
              qrow ∈ Finset.univ.filter
                (fun j => v j ∈ L.labels i) := by
            simp [hvq, ha]
          have hpos :
              0 < (Finset.univ.filter
                (fun j => v j ∈ L.labels i)).card :=
            Finset.card_pos.mpr ⟨qrow, hmem⟩
          rw [(hprofile v hvC).1 i] at hpos
          exact hi hpos
        let S₂ : Nat :=
          ∑ i ∈ Finset.univ.filter (fun i => 0 < k i),
            (L.labels i).card *
              ProfileBaseCount L (r - 2) (ProfileDecrement k i)
        have hsumT :
            (∑ i, ∑ a ∈ L.labels i,
              (CoordinateSlice
                (CoordinateSlice C p 0) qrow a).card) ≤ S₂ := by
          calc
            (∑ i, ∑ a ∈ L.labels i,
                (CoordinateSlice
                  (CoordinateSlice C p 0) qrow a).card) ≤
                ∑ i,
                  if 0 < k i then
                    (L.labels i).card *
                      ProfileBaseCount L (r - 2)
                        (ProfileDecrement k i)
                  else 0 := by
              apply Finset.sum_le_sum
              intro i _
              by_cases hi : 0 < k i
              · rw [if_pos hi]
                calc
                  (∑ a ∈ L.labels i,
                      (CoordinateSlice
                        (CoordinateSlice C p 0) qrow a).card) ≤
                      ∑ _a ∈ L.labels i,
                        ProfileBaseCount L (r - 2)
                          (ProfileDecrement k i) := by
                    apply Finset.sum_le_sum
                    intro a ha
                    exact hpartCard i hi a ha
                  _ =
                      (L.labels i).card *
                        ProfileBaseCount L (r - 2)
                          (ProfileDecrement k i) := by simp
              · rw [if_neg hi]
                exact le_of_eq (Finset.sum_eq_zero (fun a ha => by
                  simp [hinactiveT i hi a ha]))
            _ = S₂ := by
              rw [← Finset.sum_filter]
        have hzeroCardLeS₂ :
            (CoordinateSlice C p 0).card ≤ S₂ := by
          rw [hpartitionT, hzeroAtT]
          simpa using hsumT
        have hpascal₂ :
            ProfileBaseCount L (r - 1) k =
              ProfileBaseCount L (r - 2) k + S₂ := by
          have hrsub : r - 2 + 1 = r - 1 := by omega
          simpa only [ProfileBaseCount, hrsub, S₂] using
            (ProfileCountPascal (F := F) (n := r - 2) L k)
        have hbasepos₂ : 0 < ProfileBaseCount L (r - 2) k :=
          base_pos k (r - 2) (by omega)
        omega
  let T : Finset (Fin (n + 1)) :=
    insert p (S₀.image p.succAbove)
  have hsupportCeq :
      SupportRows
          ({ rowCount := n + 1, columns := C } : VectorFamily F) = T := by
    apply Finset.Subset.antisymm
    · intro q hq
      obtain ⟨x, hxC, hxq⟩ : ∃ x ∈ C, x q ≠ 0 := by
        simpa [SupportRows] using hq
      by_cases hqp : q = p
      · simp [T, hqp]
      · obtain ⟨t, htq⟩ := Fin.exists_succAbove_eq hqp
        subst q
        rw [Finset.mem_insert]
        right
        rw [Finset.mem_image]
        refine ⟨t, ?_, rfl⟩
        rcases (hprofile x hxC).2 p with hxp | ⟨i, hxi⟩
        · apply hzeroSupportSubset
          change t ∈
            Finset.univ.filter
              (fun j : Fin n =>
                ∃ y ∈
                  (DeleteCoordinate (CoordinateSlice C p 0) p).columns,
                  y j ≠ 0)
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, p.removeNth x, ?_, ?_⟩
          · exact Finset.mem_image.mpr
              ⟨x, Finset.mem_filter.mpr ⟨hxC, hxp⟩, rfl⟩
          · simpa [Fin.removeNth_apply] using hxq
        · have hi : 0 < k i := by
            have hmem :
                p ∈ Finset.univ.filter
                  (fun j => x j ∈ L.labels i) := by
              simp [hxi]
            have hpos :
                0 < (Finset.univ.filter
                  (fun j => x j ∈ L.labels i)).card :=
              Finset.card_pos.mpr ⟨p, hmem⟩
            rw [(hprofile x hxC).1 i] at hpos
            exact hpos
          rw [← hcommonSupport i hi (x p) hxi]
          change t ∈
            Finset.univ.filter
              (fun j : Fin n =>
                ∃ y ∈
                  (DeleteCoordinate
                    (CoordinateSlice C p (x p)) p).columns,
                  y j ≠ 0)
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, p.removeNth x, ?_, ?_⟩
          · exact Finset.mem_image.mpr
              ⟨x, Finset.mem_filter.mpr ⟨hxC, rfl⟩, rfl⟩
          · simpa [Fin.removeNth_apply] using hxq
    · intro q hq
      rw [Finset.mem_insert] at hq
      rcases hq with rfl | hq
      · exact hpSupport
      · rcases Finset.mem_image.mp hq with ⟨t, htS₀, rfl⟩
        rw [← hcommonSupport i₀ hi₀ a₀ ha₀] at htS₀
        obtain ⟨y, hyD, hyt⟩ :
            ∃ y ∈
                (DeleteCoordinate (CoordinateSlice C p a₀) p).columns,
              y t ≠ 0 := by
          change t ∈
            Finset.univ.filter
              (fun j : Fin n =>
                ∃ y ∈
                    (DeleteCoordinate
                      (CoordinateSlice C p a₀) p).columns,
                  y j ≠ 0) at htS₀
          exact (Finset.mem_filter.mp htS₀).2
        rcases Finset.mem_image.mp hyD with ⟨x, hxSlice, hxdel⟩
        change p.succAbove t ∈
          Finset.univ.filter
            (fun q : Fin (n + 1) => ∃ z ∈ C, z q ≠ 0)
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, x,
          (Finset.mem_filter.mp hxSlice).1, ?_⟩
        have hcoord := congrFun hxdel t
        intro hxzero
        apply hyt
        rw [← hcoord]
        simpa [Fin.removeNth_apply] using hxzero
  have hTcard : T.card = r := by
    have hpnot : p ∉ S₀.image p.succAbove := by
      intro hp
      rcases Finset.mem_image.mp hp with ⟨t, _, ht⟩
      exact Fin.succAbove_ne p t ht
    dsimp [T]
    rw [Finset.card_insert_of_notMem hpnot,
      Finset.card_image_of_injective S₀ Fin.succAbove_right_injective,
      hS₀card]
    omega
  have hsupportCcard :
      (SupportRows
        ({ rowCount := n + 1, columns := C } : VectorFamily F)).card = r := by
    rw [hsupportCeq, hTcard]
  have hCbase :
      C.card ≤ ProfileBaseCount L r k := by
    exact card_le_base_of_support
      ({ rowCount := n + 1, columns := C } : VectorFamily F)
      k r (by simpa using hprofile) hsupportCcard
  have hEeq : E = ProfileBaseCount L r k := by
    have hCE : C.card = E := by simpa [E] using hextremal
    omega
  refine ⟨?_, hsupportCcard, p, hzeroSlice, ?_, hactiveCardEq, ?_⟩
  · simpa [E] using hEeq
  · simpa [Eprev] using hzeroCardEq
  · exact ⟨S₀, hS₀card, hcommonSupport, hzeroSupportSubset⟩
