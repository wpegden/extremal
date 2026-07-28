import Tablet.ActiveLabelFamily
import Tablet.ActiveProfile
import Tablet.ActiveProfileProperties
import Tablet.IsShiftedProfile
import Mathlib.Tactic

-- [TABLET NODE: ActiveProfileShiftedEquiv]
theorem ActiveProfileShiftedEquiv {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (k : Fin s → Nat)
    (htotal : 0 < ∑ i, k i)
    (hregime : s = 1 ∨ ∀ i, (L.labels i).card = 1) :
    IsShiftedProfile L k ↔
      IsShiftedProfile (ActiveLabelFamily L k) (ActiveProfile k) := by
-- BODY
  classical
  let rho := ActiveProfileReindex k
  have sum_active_eq (ell : Fin s → F) :
      (∑ j, (ActiveProfile k j : F) * ell (rho j).1) =
        ∑ i, (k i : F) * ell i := by
    change
      (∑ j, (k (rho j).1 : F) * ell (rho j).1) =
        ∑ i, (k i : F) * ell i
    calc
      _ = ∑ z : ActiveProfileIndex k, (k z.1 : F) * ell z.1 := by
        exact Equiv.sum_comp rho (fun z => (k z.1 : F) * ell z.1)
      _ = ∑ i, (k i : F) * ell i := by
        have hsplit :=
          Fintype.sum_subtype_add_sum_subtype
            (fun i : Fin s => 0 < k i)
            (fun i => (k i : F) * ell i)
        have hzero :
            (∑ i : {i : Fin s // ¬ 0 < k i}, (k i.1 : F) * ell i.1) = 0 := by
          apply Finset.sum_eq_zero
          intro i hi
          have hki : k i.1 = 0 := Nat.eq_zero_of_not_pos i.2
          simp [hki]
        rw [hzero, add_zero] at hsplit
        exact hsplit
  constructor
  · rintro ⟨ell, hlabels, hsum⟩
    refine ⟨fun j => ell (rho j).1, ?_, ?_⟩
    · intro j
      change L.labels (rho j).1 = {ell (rho j).1}
      exact hlabels (rho j).1
    · rw [sum_active_eq]
      exact hsum
  · rintro ⟨a, halabels, hasum⟩
    have hexists :
        ∃ ell : Fin s → F,
          (∀ i, L.labels i = {ell i}) ∧
          (∀ j, ell (rho j).1 = a j) := by
      rcases hregime with hs | hsingle
      · have hpos : ∀ i, 0 < k i :=
          ((ActiveProfileProperties k (fun _ => 1) htotal (by simp)).2.2.2.1 hs).1
        let ell : Fin s → F :=
          fun i => a (rho.symm ⟨i, hpos i⟩)
        refine ⟨ell, ?_, ?_⟩
        · intro i
          have hi := halabels (rho.symm ⟨i, hpos i⟩)
          change
            L.labels (rho (rho.symm ⟨i, hpos i⟩)).1 =
              {a (rho.symm ⟨i, hpos i⟩)} at hi
          simpa [ell] using hi
        · intro j
          simp [ell]
      · choose ell hell using fun i => Finset.card_eq_one.mp (hsingle i)
        refine ⟨ell, hell, ?_⟩
        intro j
        have hj := halabels j
        change L.labels (rho j).1 = {a j} at hj
        rw [hell (rho j).1] at hj
        simpa using hj
    obtain ⟨ell, hlabels, hagree⟩ := hexists
    refine ⟨ell, hlabels, ?_⟩
    rw [← sum_active_eq]
    convert hasum using 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [hagree j]
