import Tablet.CoWeight
import Tablet.CoWeightExtremal
import Tablet.CoWeightLayerSize
import Tablet.CoordinateHyperplaneBound
import Tablet.ExactCoWeightCount
import Tablet.ExistsRowHyperplaneEncoding
import Tablet.LinearRank
import Tablet.NoncoordinateHyperplaneDeficit
import Tablet.RankDeficientCoWeightDeficit
import Tablet.VectorFamily

-- [TABLET NODE: TCoNonzero]
theorem TCoNonzero
    (F : Type) [Field F] [Fintype F] (r k : Nat)
    (hq : Fintype.card F ≠ 2) (hk : 1 ≤ k)
    (hlinear : 3 * (Fintype.card F) ^ 2 * k ≤ r)
    (hquadratic : Fintype.card F * k ^ 3 ≤ r ^ 2) :
    CoWeightExtremal F r {i | i = k} =
        CoWeightLayerSize (Fintype.card F) r k ∧
      ∀ C : VectorFamily F,
        (∀ x ∈ C.columns, CoWeight x = k) →
        LinearRank C ≤ r →
        C.columns.card =
            CoWeightLayerSize (Fintype.card F) r k →
        C.rowCount = r ∧
          ∀ x : Fin C.rowCount → F,
            x ∈ C.columns ↔ CoWeight x = k := by
-- BODY
  classical
  let q := Fintype.card F
  let L := CoWeightLayerSize q r k
  have hq2 : 2 ≤ q := by
    dsimp only [q]
    exact Fintype.one_lt_card
  have hq3 : 3 ≤ q := by omega
  have hkr : k ≤ r := by
    have hfactor : 1 ≤ 3 * q ^ 2 := by nlinarith
    calc
      k = 1 * k := by simp
      _ ≤ (3 * q ^ 2) * k := Nat.mul_le_mul_right k hfactor
      _ = 3 * q ^ 2 * k := by ring
      _ ≤ r := by simpa only [q] using hlinear
  have hLpos : 0 < L := by
    unfold L CoWeightLayerSize
    exact Nat.mul_pos (Nat.choose_pos hkr) (pow_pos (by omega) _)
  let full : Finset (Fin r → F) :=
    Finset.univ.filter fun x => CoWeight x = k
  let fullFamily : VectorFamily F :=
    { rowCount := r
      columns := full }
  have hfull_columns :
      ∀ x ∈ fullFamily.columns, CoWeight x ∈ {i | i = k} := by
    intro x hx
    simpa only [fullFamily, full, Finset.mem_filter, Finset.mem_univ,
      true_and, Set.mem_setOf_eq] using hx
  have hfull_card : fullFamily.columns.card = L := by
    have hcoe :
        (full : Set (Fin r → F)) = {x | CoWeight x = k} := by
      ext x
      simp only [full, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and, Set.mem_setOf_eq]
    calc
      fullFamily.columns.card = (full : Set (Fin r → F)).ncard := by
        simp only [fullFamily, Set.ncard_coe_finset]
      _ = Set.ncard {x : Fin r → F | CoWeight x = k} := by rw [hcoe]
      _ = r.choose k * (Fintype.card F - 1) ^ (r - k) :=
        ExactCoWeightCount F r k
      _ = L := by rfl
  have hfull_rank : LinearRank fullFamily ≤ r := by
    unfold LinearRank
    calc
      Module.finrank F
          (Submodule.span F
            (fullFamily.columns : Set (Fin fullFamily.rowCount → F))) ≤
          Module.finrank F (Fin fullFamily.rowCount → F) :=
        Submodule.finrank_le _
      _ = r := by
        rw [Module.finrank_pi, Fintype.card_fin]
  let A :=
    AttainableCardinalities (LinearRank (F := F))
      (fun _ x => CoWeight x ∈ {i | i = k}) r
  have hLmem : L ∈ A := by
    exact ⟨fullFamily, hfull_rank, hfull_columns, hfull_card⟩
  have hupper : ∀ m ∈ A, m ≤ L := by
    intro m hm
    obtain ⟨C, hCrank, hCcols, rfl⟩ := hm
    have hCcols' : ∀ x ∈ C.columns, CoWeight x = k := by
      intro x hx
      simpa only [Set.mem_setOf_eq] using hCcols x hx
    by_cases hCnonempty : C.columns.Nonempty
    · rcases hCrank.lt_or_eq with hranklt | hrankeq
      · exact (RankDeficientCoWeightDeficit F C r k hq hk hlinear
          hCcols' hranklt).le
      · obtain ⟨E⟩ :=
          ExistsRowHyperplaneEncoding F C r k hrankeq hCcols' hCnonempty
        by_cases hnoncoordinate :
            ∃ i : Fin C.rowCount,
              2 ≤ Set.ncard {j : Fin r | E.normal i j ≠ 0}
        · exact (NoncoordinateHyperplaneDeficit F C r k hq hk hlinear E
            hnoncoordinate).le
        · have hcoordinate : ∀ i : Fin C.rowCount,
              E.normal i = 0 ∨
                Set.ncard {j : Fin r | E.normal i j ≠ 0} = 1 := by
            intro i
            by_cases hi : E.normal i = 0
            · exact Or.inl hi
            · apply Or.inr
              have hlt :
                  Set.ncard {j : Fin r | E.normal i j ≠ 0} < 2 := by
                apply Nat.lt_of_not_ge
                intro hge
                exact hnoncoordinate ⟨i, hge⟩
              have hne :
                  Set.ncard {j : Fin r | E.normal i j ≠ 0} ≠ 0 := by
                intro hzero
                have hempty :
                    {j : Fin r | E.normal i j ≠ 0} = ∅ :=
                  (Set.ncard_eq_zero).mp hzero
                apply hi
                funext j
                by_contra hj
                have hjmem :
                    j ∈ ({j : Fin r | E.normal i j ≠ 0} : Set _) := hj
                rw [hempty] at hjmem
                exact hjmem
              omega
          exact (CoordinateHyperplaneBound F C r k hq hk hlinear E
            hcoordinate).1
    · have hempty : C.columns = ∅ := Finset.not_nonempty_iff_eq_empty.mp
          hCnonempty
      simp [hempty]
  have hAbdd : BddAbove A := ⟨L, hupper⟩
  have hextremal : CoWeightExtremal F r {i | i = k} = L := by
    unfold CoWeightExtremal
    change sSup A = L
    apply le_antisymm
    · exact csSup_le ⟨L, hLmem⟩ hupper
    · exact le_csSup hAbdd hLmem
  refine ⟨by simpa only [q, L] using hextremal, ?_⟩
  intro C hCcols hCrank hCcard
  have hCnonempty : C.columns.Nonempty := by
    apply Finset.card_pos.mp
    rw [hCcard]
    simpa only [q, L] using hLpos
  have hCrankEq : LinearRank C = r := by
    have hnlt : ¬ LinearRank C < r := by
      intro hlt
      have hdeficit :=
        RankDeficientCoWeightDeficit F C r k hq hk hlinear hCcols hlt
      rw [hCcard] at hdeficit
      exact (Nat.lt_irrefl _ hdeficit)
    exact Nat.le_antisymm hCrank (Nat.le_of_not_gt hnlt)
  obtain ⟨E⟩ :=
    ExistsRowHyperplaneEncoding F C r k hCrankEq hCcols hCnonempty
  have hnot_noncoordinate :
      ¬ ∃ i : Fin C.rowCount,
        2 ≤ Set.ncard {j : Fin r | E.normal i j ≠ 0} := by
    rintro ⟨i, hi⟩
    have hdeficit :=
      NoncoordinateHyperplaneDeficit F C r k hq hk hlinear E ⟨i, hi⟩
    rw [hCcard] at hdeficit
    exact (Nat.lt_irrefl _ hdeficit)
  have hcoordinate : ∀ i : Fin C.rowCount,
      E.normal i = 0 ∨
        Set.ncard {j : Fin r | E.normal i j ≠ 0} = 1 := by
    intro i
    by_cases hi : E.normal i = 0
    · exact Or.inl hi
    · apply Or.inr
      have hlt :
          Set.ncard {j : Fin r | E.normal i j ≠ 0} < 2 := by
        apply Nat.lt_of_not_ge
        intro hge
        exact hnot_noncoordinate ⟨i, hge⟩
      have hne :
          Set.ncard {j : Fin r | E.normal i j ≠ 0} ≠ 0 := by
        intro hzero
        have hempty :
            {j : Fin r | E.normal i j ≠ 0} = ∅ :=
          (Set.ncard_eq_zero).mp hzero
        apply hi
        funext j
        by_contra hj
        have hjmem :
            j ∈ ({j : Fin r | E.normal i j ≠ 0} : Set _) := hj
        rw [hempty] at hjmem
        exact hjmem
      omega
  exact (CoordinateHyperplaneBound F C r k hq hk hlinear E
    hcoordinate).2 hCcard
