import Tablet.CoordinateSlice
import Tablet.DeleteCoordinate
import Tablet.IsProfile
import Tablet.LabelFamily
import Tablet.ProfileDecrement

-- [TABLET NODE: ProfileSliceDecomposition]
theorem ProfileSliceDecomposition {F : Type} [Field F] {s n : Nat}
    (L : LabelFamily F s) (k : Fin s → Nat)
    (C : Finset (Fin (n + 1) → F)) (p : Fin (n + 1))
    (hprofile : ∀ x ∈ C, IsProfile L k x) :
    C.card =
        (CoordinateSlice C p 0).card +
          ∑ i, ∑ a ∈ L.labels i, (CoordinateSlice C p a).card ∧
      (∀ x ∈ (DeleteCoordinate (CoordinateSlice C p 0) p).columns,
        IsProfile L k x) ∧
      ∀ i, 0 < k i → ∀ a ∈ L.labels i,
        ∀ x ∈ (DeleteCoordinate (CoordinateSlice C p a) p).columns,
          IsProfile L (ProfileDecrement k i) x := by
-- BODY
  classical
  have delete_count (x : Fin (n + 1) → F) (i : Fin s) :
      (Finset.univ.filter fun q : Fin n =>
          x (p.succAbove q) ∈ L.labels i).card =
        ((Finset.univ.filter fun q : Fin (n + 1) =>
          x q ∈ L.labels i).erase p).card := by
    refine Finset.card_bij (fun q _ => p.succAbove q) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      simp [hq, Fin.succAbove_ne]
    · intro q₁ hq₁ q₂ hq₂ heq
      exact Fin.succAbove_right_injective heq
    · intro q hq
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
        true_and] at hq
      rcases Fin.exists_succAbove_eq hq.1 with ⟨j, hj⟩
      refine ⟨j, ?_, hj⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hj]
      exact hq.2
  constructor
  · have slice_card (a : F) :
        (CoordinateSlice C p a).card =
          ∑ x ∈ C, if x p = a then 1 else 0 := by
      simp [CoordinateSlice, Finset.sum_boole]
    simp_rw [slice_card]
    rw [Finset.card_eq_sum_ones]
    have hcomm :
        (∑ i, ∑ a ∈ L.labels i, ∑ x ∈ C,
            if x p = a then 1 else 0) =
          ∑ x ∈ C, ∑ i, ∑ a ∈ L.labels i,
            if x p = a then 1 else 0 := by
      calc
        (∑ i, ∑ a ∈ L.labels i, ∑ x ∈ C,
            if x p = a then 1 else 0) =
            ∑ i, ∑ x ∈ C, ∑ a ∈ L.labels i,
              if x p = a then 1 else 0 := by
                apply Finset.sum_congr rfl
                intro i hi
                rw [Finset.sum_comm]
        _ = ∑ x ∈ C, ∑ i, ∑ a ∈ L.labels i,
              if x p = a then 1 else 0 := by
                rw [Finset.sum_comm]
    rw [hcomm, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    rcases (hprofile x hx).2 p with hzero | ⟨i, hi⟩
    · simp [hzero, L.zero_not_mem]
    · have hne : x p ≠ 0 := by
        intro hzero
        exact L.zero_not_mem i (hzero ▸ hi)
      rw [if_neg hne, zero_add]
      rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro j hj hji
        have hnot : x p ∉ L.labels j := by
          intro hjmem
          exact Finset.disjoint_left.mp (L.pairwise_disjoint hji) hjmem hi
        simp [hnot]
      · simp
  constructor
  · intro y hy
    change y ∈ (CoordinateSlice C p 0).image
      (fun x => p.removeNth x) at hy
    rcases Finset.mem_image.mp hy with ⟨x, hxslice, rfl⟩
    rcases Finset.mem_filter.mp hxslice with ⟨hxC, hxp⟩
    constructor
    · intro i
      simp only [Fin.removeNth_apply]
      have hpnot :
          p ∉ Finset.univ.filter
            (fun q : Fin (n + 1) => x q ∈ L.labels i) := by
        simp [hxp, L.zero_not_mem]
      calc
        _ = ((Finset.univ.filter fun q : Fin (n + 1) =>
              x q ∈ L.labels i).erase p).card := by
            convert delete_count x i using 1
        _ = (Finset.univ.filter fun q : Fin (n + 1) =>
              x q ∈ L.labels i).card := by
            rw [Finset.erase_eq_of_notMem hpnot]
        _ = k i := (hprofile x hxC).1 i
    · intro q
      simpa only [Fin.removeNth_apply] using
        (hprofile x hxC).2 (p.succAbove q)
  · intro i hki a ha y hy
    change y ∈ (CoordinateSlice C p a).image
      (fun x => p.removeNth x) at hy
    rcases Finset.mem_image.mp hy with ⟨x, hxslice, rfl⟩
    rcases Finset.mem_filter.mp hxslice with ⟨hxC, hxp⟩
    have hxp' : x p = a := by
      simpa [CoordinateSlice] using hxp
    constructor
    · intro j
      simp only [Fin.removeNth_apply]
      by_cases hji : j = i
      · subst j
        have hpmem :
            p ∈ Finset.univ.filter
              (fun q : Fin (n + 1) => x q ∈ L.labels i) := by
          simp [hxp', ha]
        calc
          _ = ((Finset.univ.filter fun q : Fin (n + 1) =>
                x q ∈ L.labels i).erase p).card := by
              convert delete_count x i using 1
          _ = (Finset.univ.filter fun q : Fin (n + 1) =>
                x q ∈ L.labels i).card - 1 :=
              Finset.card_erase_of_mem hpmem
          _ = k i - 1 := by rw [(hprofile x hxC).1 i]
          _ = ProfileDecrement k i i := by
              simp [ProfileDecrement]
      · have hpnot :
            p ∉ Finset.univ.filter
              (fun q : Fin (n + 1) => x q ∈ L.labels j) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hxp']
          intro haj
          exact Finset.disjoint_left.mp (L.pairwise_disjoint hji) haj ha
        calc
          _ = ((Finset.univ.filter fun q : Fin (n + 1) =>
                x q ∈ L.labels j).erase p).card := by
              convert delete_count x j using 1
          _ = (Finset.univ.filter fun q : Fin (n + 1) =>
                x q ∈ L.labels j).card := by
              rw [Finset.erase_eq_of_notMem hpnot]
          _ = k j := (hprofile x hxC).1 j
          _ = ProfileDecrement k i j := by
              simp [ProfileDecrement, hji]
    · intro q
      simpa only [Fin.removeNth_apply] using
        (hprofile x hxC).2 (p.succAbove q)
