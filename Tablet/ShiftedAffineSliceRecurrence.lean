import Tablet.AffineProfileExtremal
import Tablet.AffineProfileShift
import Tablet.AffineRankSandwich
import Tablet.CIdealBound
import Tablet.ExactProfileCardinalityLe
import Tablet.ExactProfileCount
import Tablet.FixedCoordinateSliceDeletion
import Tablet.FullProfileConstruction
import Tablet.FullProfileFamily
import Tablet.IsProfile
import Tablet.IsProfileUnion
import Tablet.LabelFamily
import Tablet.LengthMonotonicity
import Tablet.ProfileBaseCount
import Tablet.ProfileDecrement
import Tablet.ProfileExtremal
import Tablet.ProfileBoxSum
import Tablet.ProfileSliceDecomposition
import Tablet.ProfileSliceRankBound
import Tablet.SupportRows

set_option maxHeartbeats 1000000

-- [TABLET NODE: ShiftedAffineSliceRecurrence]
theorem ShiftedAffineSliceRecurrence {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (k : Fin s → Nat) (r : Nat)
    (hs : 0 < s)
    (hregime : s = 1 ∨ ∀ i, (L.labels i).card = 1)
    (hweight : 2 ≤ ∑ i, k i)
    (hr : (∑ i, k i) + 1 ≤ r) :
    AffineProfileExtremal L (r + AffineProfileShift L) {k' | k' = k} ≤
      AffineProfileExtremal L (r - 1 + AffineProfileShift L) {k' | k' = k} +
        ∑ i ∈ Finset.univ.filter (fun i => 0 < k i),
          (L.labels i).card *
            AffineProfileExtremal L (r - 1 + AffineProfileShift L)
              {k' | k' = ProfileDecrement k i} := by
-- BODY
  classical
  let affineExact (t : Nat) (sprofile : Fin s → Nat) : Set Nat :=
    AttainableCardinalities (AffineRank (F := F))
      (fun _ x => IsProfileUnion L {h | h = sprofile} x) t
  have affine_nonempty (t : Nat) (sprofile : Fin s → Nat) :
      (affineExact t sprofile).Nonempty := by
    refine ⟨0, ?_⟩
    let C : VectorFamily F := { rowCount := 0, columns := ∅ }
    refine ⟨C, ?_, ?_, rfl⟩
    · dsimp [C, AffineRank]
      rw [Finset.coe_empty, Set.image_empty, Submodule.span_empty]
      simp
    · simp [C]
  have affine_bdd (t : Nat) (sprofile : Fin s → Nat) :
      BddAbove (affineExact t sprofile) := by
    refine ⟨ProfileBoxSum L t sprofile, ?_⟩
    intro q hq
    rcases hq with ⟨C, hCrank, hCprofile, hCcard⟩
    have hprofile : ∀ x ∈ C.columns, IsProfile L sprofile x := by
      intro x hx
      rcases hCprofile x hx with ⟨h, hh, hhx⟩
      change h = sprofile at hh
      simpa [hh] using hhx
    calc
      q = C.columns.card := hCcard.symm
      _ ≤ ProfileExtremal L t {h | h = sprofile} :=
        ExactProfileCardinalityLe L t sprofile C
          ((AffineRankSandwich C).1.trans hCrank) hprofile
      _ ≤ ProfileBoxSum L t sprofile :=
        (CIdealBound (ZMod 2) hs L t 0 sprofile).2.1
  have affine_mem_le (t : Nat) (sprofile : Fin s → Nat)
      (q : Nat) (hq : q ∈ affineExact t sprofile) :
      q ≤ AffineProfileExtremal L t {h | h = sprofile} := by
    unfold AffineProfileExtremal
    exact le_csSup (affine_bdd t sprofile) hq
  have htop :
      sSup (affineExact (r + AffineProfileShift L) k) ∈
        affineExact (r + AffineProfileShift L) k :=
    Nat.sSup_mem (affine_nonempty _ _) (affine_bdd _ _)
  rcases htop with ⟨C, hCrank, hCprofileUnion, hCcard⟩
  have hCprofile : ∀ x ∈ C.columns, IsProfile L k x := by
    intro x hx
    rcases hCprofileUnion x hx with ⟨h, hh, hhx⟩
    change h = k at hh
    simpa [hh] using hhx
  change
    sSup (affineExact (r + AffineProfileShift L) k) ≤
      AffineProfileExtremal L (r - 1 + AffineProfileShift L)
          {k' | k' = k} +
        ∑ i ∈ Finset.univ.filter (fun i => 0 < k i),
          (L.labels i).card *
            AffineProfileExtremal L (r - 1 + AffineProfileShift L)
              {k' | k' = ProfileDecrement k i}
  rw [← hCcard]
  by_cases hCempty : C.columns = ∅
  · simp [hCempty]
  have hCnonempty : C.columns.Nonempty := Finset.nonempty_iff_ne_empty.mpr hCempty
  by_cases hall :
      ∀ p ∈ SupportRows C, ∀ x ∈ C.columns, x p ≠ 0
  · obtain ⟨x, hxC⟩ := hCnonempty
    have hsupport_eq :
        SupportRows C = Finset.univ.filter (fun p => x p ≠ 0) := by
      ext p
      constructor
      · intro hp
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ p, hall p hp x hxC⟩
      · intro hp
        rw [Finset.mem_filter] at hp
        simp only [SupportRows, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨x, hxC, hp.2⟩
    have hnonzero_card :
        (Finset.univ.filter (fun p => x p ≠ 0)).card = ∑ i, k i := by
      have hpoint (p : Fin C.rowCount) :
          (if x p ≠ 0 then 1 else 0) =
            ∑ i, if x p ∈ L.labels i then 1 else 0 := by
        rcases (hCprofile x hxC).2 p with hzero | ⟨i, hi⟩
        · simp [hzero, L.zero_not_mem]
        · have hne : x p ≠ 0 := by
            intro hzero
            exact L.zero_not_mem i (hzero ▸ hi)
          rw [if_pos hne]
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
        _ = ∑ i, k i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_filter]
          simpa using (hCprofile x hxC).1 i
    have hsupport_card : (SupportRows C).card = ∑ i, k i := by
      rw [hsupport_eq, hnonzero_card]
    have hsupport_type_card :
        Fintype.card {p : Fin C.rowCount // p ∈ SupportRows C} =
          ∑ i, k i := by
      simpa using hsupport_card
    let e :
        {p : Fin C.rowCount // p ∈ SupportRows C} ≃
          Fin (∑ i, k i) :=
      (Fintype.equivFin
        {p : Fin C.rowCount // p ∈ SupportRows C}).trans
          (Equiv.cast (congrArg Fin hsupport_type_card))
    let restrict :
        (Fin C.rowCount → F) → (Fin (∑ i, k i) → F) :=
      fun z j => z (e.symm j).1
    have hzero_off_support (z : Fin C.rowCount → F)
        (hzC : z ∈ C.columns) (p : Fin C.rowCount)
        (hp : p ∉ SupportRows C) : z p = 0 := by
      by_contra hzp
      apply hp
      simp only [SupportRows, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨z, hzC, hzp⟩
    have hrestrict_inj :
        Set.InjOn restrict (C.columns : Set (Fin C.rowCount → F)) := by
      intro z hzC w hwC hzw
      funext p
      by_cases hp : p ∈ SupportRows C
      · have hcoord := congrFun hzw (e ⟨p, hp⟩)
        simpa [restrict] using hcoord
      · rw [hzero_off_support z hzC p hp,
          hzero_off_support w hwC p hp]
    let D : VectorFamily F :=
      { rowCount := ∑ i, k i
        columns := C.columns.image restrict }
    have hDcard : D.columns.card = C.columns.card := by
      dsimp [D]
      exact Finset.card_image_of_injOn hrestrict_inj
    have hDprofile : ∀ y ∈ D.columns, IsProfile L k y := by
      intro y hy
      change y ∈ C.columns.image restrict at hy
      rcases Finset.mem_image.mp hy with ⟨z, hzC, rfl⟩
      constructor
      · intro i
        have hcount :
            (Finset.univ.filter
                (fun j : Fin (∑ i, k i) =>
                  restrict z j ∈ L.labels i)).card =
              (Finset.univ.filter
                (fun p : Fin C.rowCount => z p ∈ L.labels i)).card := by
          refine Finset.card_bij
            (fun j _ => (e.symm j).1) ?_ ?_ ?_
          · intro j hj
            rw [Finset.mem_filter] at hj ⊢
            exact ⟨Finset.mem_univ _, hj.2⟩
          · intro j₁ hj₁ j₂ hj₂ heq
            have hsub : e.symm j₁ = e.symm j₂ := Subtype.ext heq
            exact e.symm.injective hsub
          · intro p hp
            rw [Finset.mem_filter] at hp
            have hpne : z p ≠ 0 := by
              intro hzero
              exact L.zero_not_mem i (hzero ▸ hp.2)
            have hpSupport : p ∈ SupportRows C := by
              simp only [SupportRows, Finset.mem_filter, Finset.mem_univ,
                true_and]
              exact ⟨z, hzC, hpne⟩
            refine ⟨e ⟨p, hpSupport⟩, ?_, ?_⟩
            · rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, by simpa [restrict] using hp.2⟩
            · simp
        rw [hcount]
        exact (hCprofile z hzC).1 i
      · intro j
        exact (hCprofile z hzC).2 (e.symm j).1
    have hfull_mem {n : Nat} {z : Fin n → F}
        (hz : IsProfile L k z) :
        z ∈ (FullProfileFamily L n k).columns := by
      change z ∈
        (Fintype.piFinset fun _ : Fin n =>
          insert 0 (Finset.univ.biUnion fun i => L.labels i)).filter
            (fun z => IsProfile L k z)
      rw [Finset.mem_filter]
      refine ⟨?_, hz⟩
      rw [Fintype.mem_piFinset]
      intro p
      rcases hz.2 p with hzero | ⟨i, hi⟩
      · simp [hzero]
      · simp
        exact Or.inr ⟨i, hi⟩
    have hDsubset :
        D.columns ⊆
          (FullProfileFamily L (∑ i, k i) k).columns := by
      intro y hy
      exact hfull_mem (hDprofile y hy)
    have hC_le_base :
        C.columns.card ≤ ProfileBaseCount L (∑ i, k i) k := by
      calc
        C.columns.card = D.columns.card := hDcard.symm
        _ ≤ (FullProfileFamily L (∑ i, k i) k).columns.card :=
          Finset.card_le_card hDsubset
        _ = ProfileBaseCount L (∑ i, k i) k := by
          simpa [ProfileBaseCount] using
            (FullProfileConstruction L (∑ i, k i) k).1
    have base_step (n : Nat) :
        ProfileBaseCount L n k ≤ ProfileBaseCount L (n + 1) k := by
      change
        ProfileMultinomial n k * LabelProduct L k ≤
          ProfileMultinomial (n + 1) k * LabelProduct L k
      rw [← ExactProfileCount L n k, ← ExactProfileCount L (n + 1) k]
      have hmono :=
        (LengthMonotonicity L {h | h = k} n (ZMod 2) 0).1
      simpa [IsProfileUnion] using hmono
    have base_mono {a b : Nat} (hab : a ≤ b) :
        ProfileBaseCount L a k ≤ ProfileBaseCount L b k := by
      induction b, hab using Nat.le_induction with
      | base => exact le_rfl
      | succ b hab ih => exact ih.trans (base_step b)
    have hsum_le : ∑ i, k i ≤ r - 1 := by
      omega
    have hbase_le_lower :
        ProfileBaseCount L (r - 1) k ≤
          AffineProfileExtremal L
            (r - 1 + AffineProfileShift L) {h | h = k} := by
      let Dfull := FullProfileFamily L (r - 1) k
      have hrpos : 0 < r - 1 := by omega
      have hfullrank :
          AffineRank Dfull ≤ r - 1 + AffineProfileShift L := by
        by_cases hshift :
            s = 1 ∧ ∃ i, 1 < (L.labels i).card
        · have hrank :=
            (FullProfileConstruction L (r - 1) k).2.2.1 hshift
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
            (FullProfileConstruction L (r - 1) k).2.1
              ⟨hrpos, hsingle⟩
          simpa [Dfull, AffineProfileShift, hshift] using hrank
      apply affine_mem_le
        (r - 1 + AffineProfileShift L) k
        (ProfileBaseCount L (r - 1) k)
      refine ⟨Dfull, hfullrank, ?_, ?_⟩
      · intro z hz
        refine ⟨k, rfl, ?_⟩
        change z ∈
          (Fintype.piFinset fun _ : Fin (r - 1) =>
            insert 0 (Finset.univ.biUnion fun i => L.labels i)).filter
              (fun z => IsProfile L k z) at hz
        exact (Finset.mem_filter.mp hz).2
      · simpa [Dfull, ProfileBaseCount] using
          (FullProfileConstruction L (r - 1) k).1
    exact (hC_le_base.trans (base_mono hsum_le)).trans
      (hbase_le_lower.trans (Nat.le_add_right _ _))
  · push Not at hall
    obtain ⟨p, hpSupport, xzero, hxzeroC, hxzero⟩ := hall
    obtain ⟨xnonzero, hxnonzeroC, hxnonzero⟩ := by
      simpa [SupportRows] using hpSupport
    rcases C with ⟨n, columns⟩
    dsimp at p xzero xnonzero hxzeroC hxnonzeroC hxzero hxnonzero
    dsimp at hCrank hCprofile hCcard ⊢
    cases n with
    | zero => exact Fin.elim0 p
    | succ n =>
      have hzeroSlice :
          (CoordinateSlice columns p 0).Nonempty := by
        refine ⟨xzero, ?_⟩
        simp [CoordinateSlice, hxzeroC, hxzero]
      have hnonzeroSlice :
          (CoordinateSlice columns p (xnonzero p)).Nonempty := by
        refine ⟨xnonzero, ?_⟩
        simp [CoordinateSlice, hxnonzeroC]
      rcases ProfileSliceDecomposition L k columns p hCprofile with
        ⟨hpartition, hzeroProfile, hactiveProfile⟩
      have hzeroRank :
          AffineRank
              (DeleteCoordinate (CoordinateSlice columns p 0) p) ≤
            r - 1 + AffineProfileShift L := by
        have hpivot :=
          ProfileSliceRankBound columns p 0 (xnonzero p)
            (Ne.symm hxnonzero) hnonzeroSlice
        have hle := hpivot.trans hCrank
        omega
      have hactiveRank (i : Fin s) (a : F)
          (ha : a ∈ L.labels i) :
          AffineRank
              (DeleteCoordinate (CoordinateSlice columns p a) p) ≤
            r - 1 + AffineProfileShift L := by
        have hane : a ≠ 0 := by
          intro hzero
          exact L.zero_not_mem i (hzero ▸ ha)
        have hpivot :=
          ProfileSliceRankBound columns p a 0 hane hzeroSlice
        have hle := hpivot.trans hCrank
        omega
      have hzeroCard :
          (CoordinateSlice columns p 0).card ≤
            AffineProfileExtremal L
              (r - 1 + AffineProfileShift L) {h | h = k} := by
        rw [← (FixedCoordinateSliceDeletion columns p 0).1]
        apply affine_mem_le
          (r - 1 + AffineProfileShift L) k
        refine ⟨DeleteCoordinate (CoordinateSlice columns p 0) p,
          hzeroRank, ?_, rfl⟩
        intro z hz
        exact ⟨k, rfl, hzeroProfile z hz⟩
      have hactiveCard (i : Fin s) (hki : 0 < k i)
          (a : F) (ha : a ∈ L.labels i) :
          (CoordinateSlice columns p a).card ≤
            AffineProfileExtremal L
              (r - 1 + AffineProfileShift L)
                {h | h = ProfileDecrement k i} := by
        rw [← (FixedCoordinateSliceDeletion columns p a).1]
        apply affine_mem_le
          (r - 1 + AffineProfileShift L) (ProfileDecrement k i)
        refine ⟨DeleteCoordinate (CoordinateSlice columns p a) p,
          hactiveRank i a ha, ?_, rfl⟩
        intro z hz
        exact ⟨ProfileDecrement k i, rfl,
          hactiveProfile i hki a ha z hz⟩
      have hinactiveSlice (i : Fin s) (hki : ¬0 < k i)
          (a : F) (ha : a ∈ L.labels i) :
          CoordinateSlice columns p a = ∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        intro hslice
        obtain ⟨z, hzslice⟩ := hslice
        have hzC : z ∈ columns :=
          (Finset.mem_filter.mp hzslice).1
        have hzp : z p = a :=
          (Finset.mem_filter.mp hzslice).2
        have hpMem :
            p ∈ Finset.univ.filter
              (fun q => z q ∈ L.labels i) := by
          simp [hzp, ha]
        have hpos :
            0 <
              (Finset.univ.filter
                (fun q => z q ∈ L.labels i)).card :=
          Finset.card_pos.mpr ⟨p, hpMem⟩
        rw [(hCprofile z hzC).1 i] at hpos
        exact hki hpos
      rw [hpartition]
      apply Nat.add_le_add hzeroCard
      calc
        (∑ i, ∑ a ∈ L.labels i,
            (CoordinateSlice columns p a).card) ≤
            ∑ i,
              if 0 < k i then
                (L.labels i).card *
                  AffineProfileExtremal L
                    (r - 1 + AffineProfileShift L)
                      {h | h = ProfileDecrement k i}
              else 0 := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hki : 0 < k i
          · rw [if_pos hki]
            calc
              (∑ a ∈ L.labels i,
                  (CoordinateSlice columns p a).card) ≤
                  ∑ _a ∈ L.labels i,
                    AffineProfileExtremal L
                      (r - 1 + AffineProfileShift L)
                        {h | h = ProfileDecrement k i} := by
                apply Finset.sum_le_sum
                intro a ha
                exact hactiveCard i hki a ha
              _ = (L.labels i).card *
                    AffineProfileExtremal L
                      (r - 1 + AffineProfileShift L)
                        {h | h = ProfileDecrement k i} := by
                simp
          · rw [if_neg hki]
            have hsum_zero :
                (∑ a ∈ L.labels i,
                  (CoordinateSlice columns p a).card) = 0 := by
              apply Finset.sum_eq_zero
              intro a ha
              simp [hinactiveSlice i hki a ha]
            rw [hsum_zero]
        _ = ∑ i ∈ Finset.univ.filter (fun i => 0 < k i),
              (L.labels i).card *
                AffineProfileExtremal L
                  (r - 1 + AffineProfileShift L)
                    {h | h = ProfileDecrement k i} := by
          rw [Finset.sum_filter]
