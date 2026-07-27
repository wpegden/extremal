import Tablet.ExactProfileCount
import Tablet.FixedCoordinateSliceDeletion
import Tablet.IsProfile
import Tablet.LabelFamily
import Tablet.LabelProduct
import Tablet.ProfileDecrement
import Tablet.ProfileMultinomial
import Tablet.ProfileSliceDecomposition

-- [TABLET NODE: ProfileCountPascal]
theorem ProfileCountPascal {F : Type} [Field F] {s n : Nat}
    (L : LabelFamily F s) (k : Fin s → Nat) :
    ProfileMultinomial (n + 1) k * LabelProduct L k =
      ProfileMultinomial n k * LabelProduct L k +
        ∑ i ∈ Finset.univ.filter (fun i => 0 < k i),
          (L.labels i).card *
            (ProfileMultinomial n (ProfileDecrement k i) *
              LabelProduct L (ProfileDecrement k i)) := by
-- BODY
  classical
  let allowed : Finset F :=
    insert 0 (Finset.univ.biUnion fun i => L.labels i)
  let C : Finset (Fin (n + 1) → F) :=
    (Fintype.piFinset fun _ => allowed).filter fun x => IsProfile L k x
  let p : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
  have hCmem (x : Fin (n + 1) → F) :
      x ∈ C ↔ IsProfile L k x := by
    rw [show C =
      (Fintype.piFinset fun _ => allowed).filter
        (fun x => IsProfile L k x) from rfl]
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · exact fun hx => hx.2
    · intro hx
      refine ⟨?_, hx⟩
      intro q
      rcases hx.2 q with hzero | ⟨i, hi⟩
      · simp [allowed, hzero]
      · simp only [allowed, Finset.mem_insert, Finset.mem_biUnion,
          Finset.mem_univ, true_and]
        exact Or.inr ⟨i, hi⟩
  have hprofile : ∀ x ∈ C, IsProfile L k x := by
    intro x hx
    exact (hCmem x).mp hx
  have filter_insert_card (P : F → Prop) [DecidablePred P]
      (a : F) (y : Fin n → F) :
      (Finset.univ.filter fun q : Fin (n + 1) =>
          P (@Fin.insertNth n (fun _ => F) p a y q)).card =
        (if P a then 1 else 0) +
          (Finset.univ.filter fun q : Fin n => P (y q)).card := by
    rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
    simp_rw [Finset.sum_filter]
    rw [Fin.sum_univ_succAbove
      (fun q : Fin (n + 1) =>
        if P (@Fin.insertNth n (fun _ => F) p a y q) then 1 else 0) p]
    simp
  let exactN (u : Fin s → Nat) : Finset (Fin n → F) :=
    (Fintype.piFinset fun _ => allowed).filter fun x => IsProfile L u x
  have hexactNmem (u : Fin s → Nat) (x : Fin n → F) :
      x ∈ exactN u ↔ IsProfile L u x := by
    rw [show exactN u =
      (Fintype.piFinset fun _ => allowed).filter
        (fun x => IsProfile L u x) from rfl]
    simp only [Finset.mem_filter, Fintype.mem_piFinset]
    constructor
    · exact fun hx => hx.2
    · intro hx
      refine ⟨?_, hx⟩
      intro q
      rcases hx.2 q with hzero | ⟨i, hi⟩
      · simp [allowed, hzero]
      · simp only [allowed, Finset.mem_insert, Finset.mem_biUnion,
          Finset.mem_univ, true_and]
        exact Or.inr ⟨i, hi⟩
  have hexactNcard (u : Fin s → Nat) :
      (exactN u).card =
        ProfileMultinomial n u * LabelProduct L u := by
    rw [← ExactProfileCount L n u]
    rw [← Set.ncard_coe_finset (exactN u)]
    congr 1
    ext x
    exact hexactNmem u x
  have hinsertZero (y : Fin n → F) (hy : IsProfile L k y) :
      IsProfile L k (@Fin.insertNth n (fun _ => F) p 0 y) := by
    constructor
    · intro i
      calc
        (Finset.univ.filter fun q : Fin (n + 1) =>
            @Fin.insertNth n (fun _ => F) p 0 y q ∈ L.labels i).card =
            (if 0 ∈ L.labels i then 1 else 0) +
              (Finset.univ.filter fun q : Fin n =>
                y q ∈ L.labels i).card :=
          filter_insert_card (fun z => z ∈ L.labels i) 0 y
        _ = k i := by simp [L.zero_not_mem i, hy.1 i]
    · intro q
      by_cases hqp : q = p
      · subst q
        left
        simp
      · rcases Fin.exists_succAbove_eq hqp with ⟨j, rfl⟩
        simpa using hy.2 j
  have hinsertLabel (i : Fin s) (hki : 0 < k i)
      (a : F) (ha : a ∈ L.labels i) (y : Fin n → F)
      (hy : IsProfile L (ProfileDecrement k i) y) :
      IsProfile L k (@Fin.insertNth n (fun _ => F) p a y) := by
    constructor
    · intro j
      calc
        (Finset.univ.filter fun q : Fin (n + 1) =>
            @Fin.insertNth n (fun _ => F) p a y q ∈ L.labels j).card =
            (if a ∈ L.labels j then 1 else 0) +
              (Finset.univ.filter fun q : Fin n =>
                y q ∈ L.labels j).card :=
          filter_insert_card (fun z => z ∈ L.labels j) a y
        _ = k j := by
          by_cases hji : j = i
          · subst j
            simp [ha, hy.1 i, ProfileDecrement]
            omega
          · have hnot : a ∉ L.labels j := by
              intro haj
              exact Finset.disjoint_left.mp
                (L.pairwise_disjoint hji) haj ha
            simp [hnot, hy.1 j, ProfileDecrement, hji]
    · intro q
      by_cases hqp : q = p
      · subst q
        right
        exact ⟨i, by simpa using ha⟩
      · rcases Fin.exists_succAbove_eq hqp with ⟨j, rfl⟩
        simpa using hy.2 j
  obtain ⟨hpartition, hzeroProfile, hlabelProfile⟩ :=
    ProfileSliceDecomposition L k C p hprofile
  have hzeroDelete :
      (DeleteCoordinate (CoordinateSlice C p 0) p).columns = exactN k := by
    ext y
    constructor
    · intro hy
      exact (hexactNmem k y).mpr (hzeroProfile y hy)
    · intro hy
      change y ∈ (CoordinateSlice C p 0).image
        (fun x => p.removeNth x)
      let x : Fin (n + 1) → F :=
        @Fin.insertNth n (fun _ => F) p 0 y
      refine Finset.mem_image.mpr ⟨x, ?_, ?_⟩
      · change x ∈ C.filter fun z => z p = 0
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · exact (hCmem x).mpr
            (hinsertZero y ((hexactNmem k y).mp hy))
        · simp [x]
      · simp [x]
  have hzeroCard :
      (CoordinateSlice C p 0).card =
        ProfileMultinomial n k * LabelProduct L k := by
    calc
      (CoordinateSlice C p 0).card =
          (DeleteCoordinate (CoordinateSlice C p 0) p).columns.card :=
        (FixedCoordinateSliceDeletion C p 0).1.symm
      _ = (exactN k).card := congrArg Finset.card hzeroDelete
      _ = ProfileMultinomial n k * LabelProduct L k := hexactNcard k
  have hlabelDelete (i : Fin s) (hki : 0 < k i)
      (a : F) (ha : a ∈ L.labels i) :
      (DeleteCoordinate (CoordinateSlice C p a) p).columns =
        exactN (ProfileDecrement k i) := by
    ext y
    constructor
    · intro hy
      exact (hexactNmem (ProfileDecrement k i) y).mpr
        (hlabelProfile i hki a ha y hy)
    · intro hy
      change y ∈ (CoordinateSlice C p a).image
        (fun x => p.removeNth x)
      let x : Fin (n + 1) → F :=
        @Fin.insertNth n (fun _ => F) p a y
      refine Finset.mem_image.mpr ⟨x, ?_, ?_⟩
      · change x ∈ C.filter fun z => z p = a
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · exact (hCmem x).mpr
            (hinsertLabel i hki a ha y
              ((hexactNmem (ProfileDecrement k i) y).mp hy))
        · simp [x]
      · simp [x]
  have hlabelCard (i : Fin s) (hki : 0 < k i)
      (a : F) (ha : a ∈ L.labels i) :
      (CoordinateSlice C p a).card =
        ProfileMultinomial n (ProfileDecrement k i) *
          LabelProduct L (ProfileDecrement k i) := by
    calc
      (CoordinateSlice C p a).card =
          (DeleteCoordinate (CoordinateSlice C p a) p).columns.card :=
        (FixedCoordinateSliceDeletion C p a).1.symm
      _ = (exactN (ProfileDecrement k i)).card :=
        congrArg Finset.card (hlabelDelete i hki a ha)
      _ = ProfileMultinomial n (ProfileDecrement k i) *
          LabelProduct L (ProfileDecrement k i) :=
        hexactNcard (ProfileDecrement k i)
  have hinactiveCard (i : Fin s) (hki : ¬ 0 < k i)
      (a : F) (ha : a ∈ L.labels i) :
      (CoordinateSlice C p a).card = 0 := by
    apply Finset.card_eq_zero.mpr
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    change x ∈ C.filter (fun z => z p = a) at hx
    rcases Finset.mem_filter.mp hx with ⟨hxC, hxp⟩
    have hpMem :
        p ∈ Finset.univ.filter (fun q : Fin (n + 1) =>
          x q ∈ L.labels i) := by
      simp [hxp, ha]
    have hpos :
        0 < (Finset.univ.filter (fun q : Fin (n + 1) =>
          x q ∈ L.labels i)).card :=
      Finset.card_pos.mpr ⟨p, hpMem⟩
    rw [(hprofile x hxC).1 i] at hpos
    exact hki hpos
  have hCcard :
      C.card =
        ProfileMultinomial (n + 1) k * LabelProduct L k := by
    rw [← ExactProfileCount L (n + 1) k]
    rw [← Set.ncard_coe_finset C]
    congr 1
    ext x
    exact hCmem x
  have hsliceSum (i : Fin s) :
      (∑ a ∈ L.labels i, (CoordinateSlice C p a).card) =
        if 0 < k i then
          (L.labels i).card *
            (ProfileMultinomial n (ProfileDecrement k i) *
              LabelProduct L (ProfileDecrement k i))
        else 0 := by
    by_cases hki : 0 < k i
    · rw [if_pos hki]
      apply Finset.sum_const_nat
      intro a ha
      exact hlabelCard i hki a ha
    · rw [if_neg hki]
      apply Finset.sum_eq_zero
      intro a ha
      exact hinactiveCard i hki a ha
  simp_rw [hsliceSum] at hpartition
  rw [hCcard, hzeroCard] at hpartition
  rw [Finset.sum_filter]
  exact hpartition
