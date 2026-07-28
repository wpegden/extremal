import Tablet.CoWeightIdealEquality
import Tablet.CoWeightZeroProjectionSaturation
import Tablet.FamilyRow
import Tablet.LinearRank
import Tablet.SparseTorusFunctional

-- [TABLET NODE: CKZero]
theorem CKZero (F : Type) [Field F] [Fintype F] (r : Nat) :
    CoWeightExtremal F r {i | i = 0} =
        (Fintype.card F - 1) ^ r ∧
      ∀ C : VectorFamily F,
        (∀ (x : C.columns) (i : Fin C.rowCount), x.1 i ≠ 0) →
        LinearRank C = r →
        C.columns.card = (Fintype.card F - 1) ^ r →
        ∃ f : Fin r → Fin C.rowCount,
          Function.Injective f ∧
          LinearIndependent F (fun j => FamilyRow C (f j)) ∧
          ∀ i : Fin C.rowCount, ∃ j : Fin r, ∃ a : F,
            FamilyRow C i = a • FamilyRow C (f j) := by
-- BODY
  classical
  constructor
  · simpa using CoWeightIdealEquality F r 0
  · intro C hnonzero hrank hcard
    obtain ⟨f, hf, hindependent, hexpand, hsaturate⟩ :=
      CoWeightZeroProjectionSaturation F r C hrank hnonzero hcard
    refine ⟨f, hf, hindependent, ?_⟩
    intro i
    rcases r with _ | r
    · have hcolumns : C.columns.Nonempty := by
        apply Finset.card_pos.mp
        rw [hcard]
        simp
      obtain ⟨x, hx⟩ := hcolumns
      obtain ⟨coefficients, hrow⟩ := hexpand i
      have hrowzero : FamilyRow C i = 0 := by
        simpa using hrow
      exfalso
      apply hnonzero ⟨x, hx⟩ i
      have heval := congrFun hrowzero ⟨x, hx⟩
      simpa [FamilyRow] using heval
    · by_cases hq : Fintype.card F = 2
      · have hnonzero_unique {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
            a = b := by
          have hunits_card :
              (Finset.univ.erase (0 : F)).card = 1 := by
            simp [hq]
          obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hunits_card
          have ha_mem : a ∈ Finset.univ.erase (0 : F) := by
            simp [ha]
          have hb_mem : b ∈ Finset.univ.erase (0 : F) := by
            simp [hb]
          rw [hu] at ha_mem hb_mem
          simp only [Finset.mem_singleton] at ha_mem hb_mem
          simpa using ha_mem.trans hb_mem.symm
        refine ⟨0, 1, ?_⟩
        simp only [one_smul]
        funext x
        exact hnonzero_unique (hnonzero x i) (hnonzero x (f 0))
      · have hq3 : 3 ≤ Fintype.card F := by
          have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
          omega
        obtain ⟨coefficients, hrow⟩ := hexpand i
        have hfunctional :
            ∀ v : Fin (Nat.succ r) → F, (∀ j, v j ≠ 0) →
              ∑ j, coefficients j * v j ≠ 0 := by
          intro v hv
          obtain ⟨x, hx⟩ := hsaturate v hv
          have heval :
              x.1 i = ∑ j, coefficients j * v j := by
            calc
              x.1 i = FamilyRow C i x := rfl
              _ = (∑ j, coefficients j • FamilyRow C (f j)) x :=
                congrFun hrow x
              _ = ∑ j, coefficients j * x.1 (f j) := by
                simp [FamilyRow]
              _ = ∑ j, coefficients j * v j := by
                apply Finset.sum_congr rfl
                intro j _
                rw [hx j]
          rw [← heval]
          exact hnonzero x i
        have hsupport_le :
            Set.ncard {j | coefficients j ≠ 0} ≤ 1 :=
          SparseTorusFunctional F hq3 coefficients hfunctional
        have hcolumns : C.columns.Nonempty := by
          apply Finset.card_pos.mp
          rw [hcard]
          exact pow_pos (by omega) _
        obtain ⟨x, hx⟩ := hcolumns
        have hsupport_nonempty :
            Set.Nonempty {j | coefficients j ≠ 0} := by
          by_contra hnone
          have hcoefficients_zero : ∀ j, coefficients j = 0 := by
            intro j
            by_contra hj
            exact hnone ⟨j, hj⟩
          have hrowzero : FamilyRow C i = 0 := by
            rw [hrow]
            simp [hcoefficients_zero]
          apply hnonzero ⟨x, hx⟩ i
          have heval := congrFun hrowzero ⟨x, hx⟩
          simpa [FamilyRow] using heval
        obtain ⟨j, hj⟩ := hsupport_nonempty
        have hsupport_unique
            (a b : Fin (Nat.succ r))
            (ha : a ∈ {j | coefficients j ≠ 0})
            (hb : b ∈ {j | coefficients j ≠ 0}) :
            a = b :=
          (Set.ncard_le_one_iff (Set.toFinite _)).mp hsupport_le ha hb
        refine ⟨j, coefficients j, ?_⟩
        rw [hrow]
        apply Finset.sum_eq_single j
        · intro b _ hbj
          have hbzero : coefficients b = 0 := by
            by_contra hb
            exact hbj (hsupport_unique b j hb hj)
          simp [hbzero]
        · simp
