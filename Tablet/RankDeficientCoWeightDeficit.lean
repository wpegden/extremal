import Tablet.AttainableCardinalities
import Tablet.CoWeightExtremal
import Tablet.CoWeightIdealEquality
import Tablet.CoWeightLayerSize
import Tablet.CoWeightLayerEstimates
import Tablet.ExactCoWeightCount
import Tablet.LengthMonotonicity
import Tablet.LinearRank

-- [TABLET NODE: RankDeficientCoWeightDeficit]
theorem RankDeficientCoWeightDeficit
    (F : Type) [Field F] [Fintype F] (C : VectorFamily F) (r k : Nat)
    (hq : Fintype.card F ≠ 2) (hk : 1 ≤ k)
    (hlarge : 3 * (Fintype.card F) ^ 2 * k ≤ r)
    (hcols : ∀ x ∈ C.columns, CoWeight x = k)
    (hrank : LinearRank C < r) :
    C.columns.card <
      CoWeightLayerSize (Fintype.card F) r k := by
-- BODY
  classical
  let q := Fintype.card F
  let d := LinearRank C
  let A :=
    AttainableCardinalities (LinearRank (F := F))
      (fun _ x => CoWeight x ∈ {i | i ≤ k}) d
  let B :=
    ∑ j ∈ Finset.range (k + 1), CoWeightLayerSize q d j
  have hq2 : 2 ≤ q := by
    dsimp only [q]
    exact Fintype.one_lt_card
  have hq3 : 3 ≤ q := by omega
  have hdr : d ≤ r - 1 := by
    dsimp only [d]
    omega
  have hmem : C.columns.card ∈ A := by
    refine ⟨C, le_rfl, ?_, rfl⟩
    intro x hx
    change CoWeight x ≤ k
    exact (hcols x hx).le
  have hsup : sSup A = B := by
    simpa [A, B, CoWeightExtremal, CoWeightLayerSize, q, d] using
      CoWeightIdealEquality F d k
  have hBpos : 0 < B := by
    have hterm : 0 < CoWeightLayerSize q d 0 := by
      unfold CoWeightLayerSize
      simp only [Nat.choose_zero_right, Nat.sub_zero, one_mul]
      exact pow_pos (by omega) _
    have hterm_le :
        CoWeightLayerSize q d 0 ≤ B := by
      dsimp only [B]
      exact Finset.single_le_sum
        (fun i _ => Nat.zero_le (CoWeightLayerSize q d i)) (by simp)
    exact hterm.trans_le hterm_le
  have hA_bdd : BddAbove A := by
    by_contra hnot
    have hzero : sSup A = 0 := Nat.sSup_of_not_bddAbove hnot
    omega
  have hcard_le_B : C.columns.card ≤ B := by
    calc
      C.columns.card ≤ sSup A := le_csSup hA_bdd hmem
      _ = B := hsup
  have count_coWeight_le (n j : Nat) :
      Set.ncard {x : Fin n → F | CoWeight x ≤ j} =
        ∑ i ∈ Finset.range (j + 1), CoWeightLayerSize q n i := by
    have h_union :
        {x : Fin n → F | CoWeight x ≤ j} =
          ⋃ i : Fin (j + 1), {x : Fin n → F | CoWeight x = i} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · intro hx
        exact ⟨⟨CoWeight x, Nat.lt_succ_iff.mpr hx⟩, rfl⟩
      · rintro ⟨i, hi⟩
        rw [hi]
        exact Nat.le_of_lt_succ i.isLt
    have h_disjoint :
        Pairwise fun i l : Fin (j + 1) =>
          Disjoint {x : Fin n → F | CoWeight x = i}
            {x : Fin n → F | CoWeight x = l} := by
      intro i l hil
      rw [Set.disjoint_left]
      intro x hxi hxl
      simp only [Set.mem_setOf_eq] at hxi hxl
      apply hil
      apply Fin.ext
      exact hxi.symm.trans hxl
    rw [h_union,
      Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) h_disjoint]
    simp_rw [ExactCoWeightCount F n]
    rw [finsum_eq_sum_of_fintype]
    simpa [CoWeightLayerSize, q] using
      Fin.sum_univ_eq_sum_range
        (fun i : Nat =>
          n.choose i * (Fintype.card F - 1) ^ (n - i)) (j + 1)
  let emptyLabels : LabelFamily F 0 :=
    { labels := fun i => Fin.elim0 i
      nonempty := fun i => Fin.elim0 i
      zero_not_mem := fun i => Fin.elim0 i
      pairwise_disjoint := fun {i} _ _ => Fin.elim0 i }
  have length_mono {a b : Nat} (hab : a ≤ b) :
      Set.ncard {x : Fin a → F | CoWeight x ≤ k} ≤
        Set.ncard {x : Fin b → F | CoWeight x ≤ k} := by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih =>
        exact ih.trans
          ((LengthMonotonicity emptyLabels ∅ b F k).2.2)
  have hsum_mono :
      B ≤
        ∑ j ∈ Finset.range (k + 1),
          CoWeightLayerSize q (r - 1) j := by
    dsimp only [B]
    rw [← count_coWeight_le d k, ← count_coWeight_le (r - 1) k]
    exact length_mono hdr
  have hstrict :
      (∑ j ∈ Finset.range (k + 1),
          CoWeightLayerSize q (r - 1) j) <
        CoWeightLayerSize q r k := by
    exact (CoWeightLayerEstimates q r k hq3 hk
      (by simpa [q] using hlarge)).1
  exact hcard_le_B.trans_lt (hsum_mono.trans_lt hstrict)
