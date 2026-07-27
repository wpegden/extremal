import Tablet.Preamble

-- [TABLET NODE: SparseTorusFunctional]
theorem SparseTorusFunctional
    (F : Type) [Field F] [Fintype F]
    (hcard : 3 ≤ Fintype.card F) {r : Nat} (coefficients : Fin r → F)
    (hnonzero :
      ∀ v : Fin r → F, (∀ i, v i ≠ 0) →
        ∑ i : Fin r, coefficients i * v i ≠ 0) :
    Set.ncard {i | coefficients i ≠ 0} ≤ 1 := by
-- BODY
  classical
  by_contra! h
  have hcard_lt : 1 < Set.ncard {i | coefficients i ≠ 0} := h
  have h_fin : Set.Finite {i | coefficients i ≠ 0} := Set.toFinite _
  have h_nontriv : Set.Nontrivial {i | coefficients i ≠ 0} :=
    (Set.one_lt_ncard_iff_nontrivial_and_finite.mp hcard_lt).1
  rcases h_nontriv with ⟨j, hj, j', hj', h_ne⟩
  simp_rw [Set.mem_setOf_eq] at hj hj'
  set q := Fintype.card F with hq
  have hq3 : 3 ≤ q := hcard
  have hq1 : 1 < q := by omega
  have h_exists_beta_ne_one : ∃ (β : Fˣ), (β : F) ≠ 1 := by
    by_contra! hall
    have h_all_one : ∀ u : Fˣ, (u : F) = 1 := hall
    have hcard_le1 : Fintype.card Fˣ ≤ 1 := by
      apply Fintype.card_le_one_iff.mpr
      intro a b
      apply Units.ext
      simpa [h_all_one]
    have hcard_units : 2 ≤ Fintype.card Fˣ := by
      have : Fintype.card Fˣ = q - 1 := Fintype.card_units F
      rw [this]
      omega
    omega
  rcases h_exists_beta_ne_one with ⟨β_unit, hβ_ne_one⟩
  set β := (β_unit : F) with hβ_def
  have hβ_ne_zero : β ≠ 0 := by
    have : IsUnit (β : F) := Units.isUnit β_unit
    intro hzero
    rw [hzero] at this
    exact this.ne_zero rfl
  let S := ((Finset.univ.erase j).erase j').sum coefficients
  have h_sum_eq (α β_val : F) : (∑ i : Fin r, coefficients i * (if i = j then α else if i = j' then β_val else 1)) =
      coefficients j * α + coefficients j' * β_val + S := by
    calc
      (∑ i : Fin r, coefficients i * (if i = j then α else if i = j' then β_val else 1)) =
          (Finset.sum Finset.univ fun i => coefficients i * (if i = j then α else if i = j' then β_val else 1)) := by simp
      _ = (Finset.sum (Finset.univ.erase j) fun i => coefficients i * (if i = j then α else if i = j' then β_val else 1)) +
          coefficients j * (if j = j then α else if j = j' then β_val else 1) := by
        rw [Finset.sum_erase_add (Finset.univ : Finset (Fin r)) _ (Finset.mem_univ j)]
      _ = (Finset.sum (Finset.univ.erase j) fun i => coefficients i * (if i = j then α else if i = j' then β_val else 1)) +
          coefficients j * α := by
        simp [h_ne.symm, h_ne]
      _ = (Finset.sum ((Finset.univ.erase j).erase j') fun i => coefficients i * (if i = j then α else if i = j' then β_val else 1)) +
          coefficients j' * (if j' = j then α else if j' = j' then β_val else 1) +
          coefficients j * α := by
        rw [Finset.sum_erase_add (Finset.univ.erase j) _ (by
          apply Finset.mem_erase.mpr
          exact ⟨h_ne.symm, Finset.mem_univ j'⟩)]
      _ = (Finset.sum ((Finset.univ.erase j).erase j') fun i => coefficients i * (if i = j then α else if i = j' then β_val else 1)) +
          coefficients j' * β_val + coefficients j * α := by simp [h_ne, h_ne.symm]
      _ = (Finset.sum ((Finset.univ.erase j).erase j') fun i => coefficients i * 1) +
          coefficients j' * β_val + coefficients j * α := by
        refine congrArg (fun t => t + coefficients j' * β_val + coefficients j * α) ?_
        apply Finset.sum_congr rfl
        intro i hi
        have hi_mem : i ∈ Finset.univ.erase j := Finset.mem_of_mem_erase hi
        have hi' : i ≠ j' := Finset.ne_of_mem_erase hi
        have hi'' : i ≠ j := Finset.ne_of_mem_erase hi_mem
        simp [hi', hi'']
      _ = S + coefficients j' * β_val + coefficients j * α := by simp [S]
      _ = coefficients j * α + coefficients j' * β_val + S := by ring
  have h_d_nonzero (α : F) (hα : α ≠ 0) (β' : F) (hβ' : β' ≠ 0) : coefficients j * α + coefficients j' * β' + S ≠ 0 := by
    intro hzero
    have hsum_zero : (∑ i : Fin r, coefficients i * (if i = j then α else if i = j' then β' else 1)) = 0 := by
      rw [h_sum_eq α β', hzero]
    have h_all_nonzero : ∀ i, (fun (i' : Fin r) => if i' = j then α else if i' = j' then β' else 1) i ≠ 0 := by
      intro i
      by_cases hi_j : i = j
      · simp [hi_j, hα]
      · by_cases hi_j' : i = j'
        · simp [hi_j', hβ', h_ne.symm]
        · simp [hi_j, hi_j']
    have h_contra := hnonzero (fun i => if i = j then α else if i = j' then β' else 1) h_all_nonzero
    rw [hsum_zero] at h_contra
    exact h_contra rfl
  have h_d_inj (β' : F) : Function.Injective (fun (α : F) => coefficients j * α + coefficients j' * β' + S) := by
    intro x y h
    have h_eq : coefficients j * x = coefficients j * y := by
      have : (fun (α : F) => coefficients j * α + coefficients j' * β' + S) x = 
             (fun (α : F) => coefficients j * α + coefficients j' * β' + S) y := h
      simpa using this
    exact mul_left_cancel₀ hj h_eq
  have h_d_zero_eq_zero (β' : F) (hβ'_ne_zero : β' ≠ 0) : coefficients j * (0 : F) + coefficients j' * β' + S = 0 := by
    let d (α : F) : F := coefficients j * α + coefficients j' * β' + S
    have h_d_inj_on : Function.Injective d := h_d_inj β'
    have h_d_values_nonzero : ∀ (α : F), α ≠ 0 → d α ≠ 0 := by
      intro α hα
      exact h_d_nonzero α hα β' hβ'_ne_zero
    let FinsetUnits : Finset F := Finset.univ.erase 0
    have h_d_image_subset_units : ∀ x, x ∈ Finset.image d FinsetUnits → x ∈ Finset.univ.erase 0 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨α, hα, rfl⟩
      have hα_ne_zero : α ≠ 0 := by
        intro hzero
        have : α ∉ Finset.univ.erase 0 := by
          simp [hzero]
        exact this hα
      have hd_ne_zero : d α ≠ 0 := h_d_values_nonzero α hα_ne_zero
      exact Finset.mem_erase.mpr ⟨hd_ne_zero, Finset.mem_univ _⟩
    have h_d_image_card : (Finset.image d FinsetUnits).card = q - 1 := by
      rw [Finset.card_image_of_injective _ h_d_inj_on]
      simp [FinsetUnits, q]
    have h_units_card : (Finset.univ.erase 0 : Finset F).card = q - 1 := by
      simp [q]
    have h_d_image_eq_units : Finset.image d FinsetUnits = Finset.univ.erase 0 :=
      Finset.eq_of_subset_of_card_le (by
        intro x hx
        exact h_d_image_subset_units x hx
      ) (by rw [h_d_image_card, h_units_card])
    by_contra! h_nonzero
    have h_d_zero_mem_units : d 0 ∈ Finset.univ.erase 0 := Finset.mem_erase.mpr ⟨h_nonzero, Finset.mem_univ _⟩
    rw [← h_d_image_eq_units] at h_d_zero_mem_units
    rcases Finset.mem_image.mp h_d_zero_mem_units with ⟨α, hα, heq⟩
    have hα_ne_zero : α ≠ 0 := by
      intro hzero
      have : α ∉ Finset.univ.erase 0 := by
        simp [hzero]
      exact this hα
    apply hα_ne_zero (h_d_inj_on heq)
  have h_d_one_zero : coefficients j * (0 : F) + coefficients j' * (1 : F) + S = 0 := by
    apply h_d_zero_eq_zero 1
    norm_num
  have h_d_beta_zero : coefficients j * (0 : F) + coefficients j' * β + S = 0 := by
    apply h_d_zero_eq_zero β hβ_ne_zero
  have h_diff : (1 - β) * coefficients j' = 0 := by
    have h1 : coefficients j' * 1 + S = 0 := by
      simpa using h_d_one_zero
    have h2 : coefficients j' * β + S = 0 := by
      simpa using h_d_beta_zero
    calc
      (1 - β) * coefficients j' = coefficients j' * 1 - coefficients j' * β := by ring
      _ = (coefficients j' * 1 + S) - (coefficients j' * β + S) := by ring
      _ = 0 - 0 := by rw [h1, h2]
      _ = 0 := by ring
  have h_factor1_ne_zero : 1 - β ≠ 0 := by
    intro hzero
    have : β = 1 := by
      calc
        β = 1 - (1 - β) := by ring
        _ = 1 - 0 := by rw [hzero]
        _ = 1 := by ring
    exact hβ_ne_one this
  rcases eq_zero_or_eq_zero_of_mul_eq_zero h_diff with h1 | h2
  · exact h_factor1_ne_zero h1
  · exact hj' h2