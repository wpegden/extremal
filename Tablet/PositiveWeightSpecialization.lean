import Tablet.AttainableCardinalities
import Tablet.IsProfileUnion
import Tablet.NonzeroLabelFamily
import Tablet.NonzeroLabelShiftedIff
import Tablet.NonzeroLabelSpecializationIdentities
import Tablet.NonzeroProfileWeightEquivalence
import Tablet.ProfileExtremal
import Tablet.TMain
import Tablet.WeightExtremal

-- [TABLET NODE: PositiveWeightSpecialization]
theorem PositiveWeightSpecialization
    (q k : Nat) (hq : 1 < q) (hk : 0 < k) :
    ∃ R : Nat, 1 ≤ R ∧
      ∀ (F : Type) [Field F] [Fintype F],
        Fintype.card F = q →
        ∀ r : Nat, R ≤ r →
          ((q = 2 ∧ Even k) →
            WeightExtremal F r {i | i = k} =
              (r + 1).choose k) ∧
          ((q ≠ 2 ∨ ¬ Even k) →
            WeightExtremal F r {i | i = k} =
              r.choose k * (q - 1) ^ k) := by
-- BODY
  classical
  obtain ⟨R, hR, hmain⟩ :=
    TMain (s := 1) (fun _ => k) (fun _ => q - 1)
      (by omega)
      (fun _ => hk)
      (fun _ => Nat.sub_pos_of_lt hq)
      (Or.inl rfl)
  refine ⟨R, hR, ?_⟩
  intro F _ _ hcard r hr
  have hlabels :
      ∀ i : Fin 1,
        ((NonzeroLabelFamily F).labels i).card = q - 1 := by
    intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    calc
      ((NonzeroLabelFamily F).labels 0).card =
          Fintype.card F - 1 :=
        (NonzeroLabelSpecializationIdentities F 0 k).1
      _ = q - 1 := by rw [hcard]
  have hext (n : Nat) :
      ProfileExtremal (NonzeroLabelFamily F) n
          {h | h = (fun _ : Fin 1 => k)} =
        WeightExtremal F n {i | i = k} := by
    unfold ProfileExtremal WeightExtremal
    congr 1
    ext m
    unfold AttainableCardinalities
    constructor
    · rintro ⟨C, hRank, hcolumns, hCcard⟩
      refine ⟨C, hRank, ?_, hCcard⟩
      intro x hx
      obtain ⟨profile, hprofile, hxprofile⟩ := hcolumns x hx
      change profile = (fun _ : Fin 1 => k) at hprofile
      subst profile
      change (Function.support x).ncard = k
      exact (NonzeroProfileWeightEquivalence x).mp hxprofile
    · rintro ⟨C, hRank, hcolumns, hCcard⟩
      refine ⟨C, hRank, ?_, hCcard⟩
      intro x hx
      refine ⟨fun _ : Fin 1 => k, rfl, ?_⟩
      apply (NonzeroProfileWeightEquivalence x).mpr
      exact hcolumns x hx
  have hbranches :=
    hmain F (NonzeroLabelFamily F) hlabels r hr
  constructor
  · intro hcase
    have hshifted :
        IsShiftedProfile (NonzeroLabelFamily F)
          (fun _ : Fin 1 => k) := by
      apply (NonzeroLabelShiftedIff F k).mpr
      exact ⟨hcard.trans hcase.1, hcase.2⟩
    have hnumber := (hbranches.1 hshifted).1
    calc
      WeightExtremal F r {i | i = k} =
          ProfileExtremal (NonzeroLabelFamily F) r
            {h | h = (fun _ : Fin 1 => k)} := (hext r).symm
      _ = ProfileMultinomial (r + 1) (fun _ : Fin 1 => k) :=
        hnumber
      _ = (r + 1).choose k :=
        (NonzeroLabelSpecializationIdentities F (r + 1) k).2.1
  · intro hcase
    have hnotshifted :
        ¬ IsShiftedProfile (NonzeroLabelFamily F)
          (fun _ : Fin 1 => k) := by
      intro hshifted
      have hiff := (NonzeroLabelShiftedIff F k).mp hshifted
      rcases hcase with hqne | hkodd
      · exact hqne (hcard.symm.trans hiff.1)
      · exact hkodd hiff.2
    have hnumber := (hbranches.2 hnotshifted).1
    calc
      WeightExtremal F r {i | i = k} =
          ProfileExtremal (NonzeroLabelFamily F) r
            {h | h = (fun _ : Fin 1 => k)} := (hext r).symm
      _ = ProfileMultinomial r (fun _ : Fin 1 => k) *
          LabelProduct (NonzeroLabelFamily F) (fun _ : Fin 1 => k) :=
        hnumber
      _ = r.choose k * (q - 1) ^ k := by
        rw [(NonzeroLabelSpecializationIdentities F r k).2.1,
          (NonzeroLabelSpecializationIdentities F r k).2.2, hcard]
