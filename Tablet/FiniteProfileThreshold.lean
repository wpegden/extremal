import Tablet.TMainNonzero

-- [TABLET NODE: FiniteProfileThreshold]
theorem FiniteProfileThreshold
    {s : Nat} (S : Finset (Fin s → Nat))
    (labelCard : Fin s → Nat)
    (hlabelCard : ∀ i, 0 < labelCard i)
    (hregime : s = 1 ∨ ∀ i, labelCard i = 1) :
    ∃ R : Nat, 1 ≤ R ∧
      (∀ k ∈ S, (∑ i, k i) + 2 ≤ R) ∧
      ∀ (F : Type) [inst : Field F] (L : LabelFamily F s),
        (∀ i, (L.labels i).card = labelCard i) →
        ∀ r, R ≤ r →
          ∀ k ∈ S.erase 0,
            (IsShiftedProfile L k →
              ProfileExtremal L r {h | h = k} =
                  ProfileMultinomial (r + 1) k ∧
                ∀ C : VectorFamily F,
                  LinearRank C ≤ r →
                  (∀ x ∈ C.columns, IsProfile L k x) →
                  C.columns.card =
                      ProfileExtremal L r {h | h = k} →
                  (SupportRows C).card = r + 1) ∧
            (¬ IsShiftedProfile L k →
              ProfileExtremal L r {h | h = k} =
                  ProfileMultinomial r k * LabelProduct L k ∧
                ∀ C : VectorFamily F,
                  LinearRank C ≤ r →
                  (∀ x ∈ C.columns, IsProfile L k x) →
                  C.columns.card =
                      ProfileExtremal L r {h | h = k} →
                  (SupportRows C).card = r) := by
-- BODY
  classical
  let q : (Fin s → Nat) → Nat := fun k =>
    if htotal : 0 < ∑ i, k i then
      Classical.choose
        (TMainNonzero k labelCard htotal hlabelCard hregime)
    else 1
  have q_spec (k : Fin s → Nat) (htotal : 0 < ∑ i, k i) :
      1 ≤ q k ∧
        ∀ (F : Type) [Field F] (L : LabelFamily F s),
          (∀ i, (L.labels i).card = labelCard i) →
          ∀ r, q k ≤ r →
            (IsShiftedProfile L k →
              ProfileExtremal L r {h | h = k} =
                  ProfileMultinomial (r + 1) k ∧
                ∀ C : VectorFamily F,
                  LinearRank C ≤ r →
                  (∀ x ∈ C.columns, IsProfile L k x) →
                  C.columns.card =
                      ProfileExtremal L r {h | h = k} →
                  (SupportRows C).card = r + 1) ∧
            (¬ IsShiftedProfile L k →
              ProfileExtremal L r {h | h = k} =
                  ProfileMultinomial r k * LabelProduct L k ∧
                ∀ C : VectorFamily F,
                  LinearRank C ≤ r →
                  (∀ x ∈ C.columns, IsProfile L k x) →
                  C.columns.card =
                      ProfileExtremal L r {h | h = k} →
                  (SupportRows C).card = r) := by
    dsimp [q]
    rw [dif_pos htotal]
    exact Classical.choose_spec
      (TMainNonzero k labelCard htotal hlabelCard hregime)
  let R : Nat :=
    1 + ∑ k ∈ S, ((∑ i, k i) + 2 + q k)
  refine ⟨R, ?_, ?_, ?_⟩
  · dsimp [R]
    omega
  · intro k hk
    have hterm :
        (∑ i, k i) + 2 + q k ≤
          ∑ h ∈ S, ((∑ i, h i) + 2 + q h) := by
      exact Finset.single_le_sum
        (f := fun h : Fin s → Nat => (∑ i, h i) + 2 + q h)
        (fun _ _ => Nat.zero_le _) hk
    dsimp [R]
    omega
  · intro F _ L hcards r hRr k hk
    have hkne : k ≠ 0 := (Finset.mem_erase.mp hk).1
    have hkS : k ∈ S := (Finset.mem_erase.mp hk).2
    have htotal : 0 < ∑ i, k i := by
      by_contra hnot
      have hsum : ∑ i, k i = 0 := Nat.eq_zero_of_not_pos hnot
      apply hkne
      funext i
      change k i = 0
      have hle : k i ≤ ∑ j, k j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      omega
    have hterm :
        (∑ i, k i) + 2 + q k ≤
          ∑ h ∈ S, ((∑ i, h i) + 2 + q h) := by
      exact Finset.single_le_sum
        (f := fun h : Fin s → Nat => (∑ i, h i) + 2 + q h)
        (fun _ _ => Nat.zero_le _) hkS
    have hqR : q k ≤ R := by
      dsimp [R]
      omega
    exact (q_spec k htotal).2 F L hcards r (hqR.trans hRr)
