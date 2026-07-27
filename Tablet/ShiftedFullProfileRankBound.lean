import Tablet.FullProfileFamily
import Tablet.IsProfile
import Tablet.IsShiftedProfile
import Tablet.LabelFamily
import Tablet.LinearRank

-- [TABLET NODE: ShiftedFullProfileRankBound]
theorem ShiftedFullProfileRankBound {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (r : Nat) (k : Fin s → Nat)
    (hshifted : IsShiftedProfile L k) :
    (∀ x ∈ (FullProfileFamily L (r + 1) k).columns,
        ∑ j, x j = 0) ∧
      LinearRank (FullProfileFamily L (r + 1) k) ≤ r := by
-- BODY
  classical
  rcases hshifted with ⟨ell, h_labels, h_sum⟩
  have h_labels_eq : ∀ i, L.labels i = {ell i} := h_labels
  have h_ell_ne_zero : ∀ i, ell i ≠ 0 := by
    intro i
    have hzero_not_mem : 0 ∉ L.labels i := L.zero_not_mem i
    rw [h_labels_eq i] at hzero_not_mem
    intro heq
    apply hzero_not_mem
    rw [heq]
    simp
  have h_ell_inj : ∀ i j, ell i = ell j → i = j := by
    intro i j heq
    by_contra hne
    have hdisj := L.pairwise_disjoint hne
    rw [h_labels_eq i, h_labels_eq j] at hdisj
    have hmem_i : ell j ∈ ({ell i} : Finset F) := by rw [← heq]; simp
    have hmem_j : ell j ∈ ({ell j} : Finset F) := by simp
    have h_inter_nonempty : (({ell i} : Finset F) ∩ ({ell j} : Finset F)).Nonempty :=
      ⟨ell j, Finset.mem_inter.mpr ⟨hmem_i, hmem_j⟩⟩
    have h_empty := Finset.disjoint_iff_inter_eq_empty.mp hdisj
    rw [h_empty] at h_inter_nonempty
    simp at h_inter_nonempty
  let σ : (Fin (r + 1) → F) →ₗ[F] F :=
    Fintype.linearCombination F (fun _ : Fin (r + 1) => (1 : F))
  have hσ_apply : ∀ x : Fin (r + 1) → F, σ x = ∑ j : Fin (r + 1), x j := by
    intro x
    simp [σ, Fintype.linearCombination_apply]
  have hσ_ne_zero : σ ≠ 0 := by
    intro h
    have h0 : σ (fun j => if j = 0 then 1 else 0) = 0 := by rw [h, LinearMap.zero_apply]
    have h1 : σ (fun j => if j = 0 then 1 else 0) = 1 := by
      simp [σ, Fintype.linearCombination_apply]
    rw [h1] at h0
    exact one_ne_zero h0
  have h_first : ∀ x ∈ (FullProfileFamily L (r + 1) k).columns, ∑ j : Fin (r + 1), x j = 0 := by
    intro x hx
    have hx_filter : x ∈ ((Fintype.piFinset fun _ : Fin (r + 1) => 
      insert 0 (Finset.univ.biUnion fun i => L.labels i))).filter (IsProfile L k) := hx
    rcases Finset.mem_filter.mp hx_filter with ⟨hx_pi, hx_profile⟩
    rcases hx_profile with ⟨h_card, h_zero_or⟩
    have hx_val : ∀ j : Fin (r + 1), x j = ∑ i : Fin s, (if x j = ell i then ell i else 0) := by
      intro j
      rcases h_zero_or j with (hz | ⟨i₀, hi₀⟩)
      · rw [hz]
        have : (∑ i : Fin s, (if (0 : F) = ell i then ell i else 0)) = 0 := by
          refine Finset.sum_eq_zero ?_
          intro i hi
          have hne : (0 : F) ≠ ell i := (h_ell_ne_zero i).symm
          simp [hne]
        rw [this]
      · have hx_eq : x j = ell i₀ := by
          rw [h_labels_eq i₀] at hi₀
          simpa using hi₀
        rw [hx_eq]
        have hsum : (∑ i : Fin s, (if ell i₀ = ell i then ell i else 0)) = ell i₀ := by
          refine (Finset.sum_eq_single i₀ ?_ ?_).trans ?_
          · intro i _ hne
            by_cases heq : ell i₀ = ell i
            · have heq_idx : i₀ = i := h_ell_inj i₀ i heq
              exfalso; exact hne heq_idx.symm
            · simp [heq]
          · intro hi
            exfalso
            exact hi (Finset.mem_univ i₀)
          · simp
        rw [hsum]
    have hsum_total : (∑ i : Fin s, (k i • ell i)) = 0 := by
      calc
        (∑ i : Fin s, (k i • ell i)) = (∑ i : Fin s, (k i : F) * ell i) := by simp [nsmul_eq_mul]
        _ = 0 := h_sum
    have h_inner : ∀ i, (∑ j : Fin (r + 1), (if x j = ell i then ell i else 0)) = (k i • ell i) := by
      intro i
      have hcard : ((Finset.univ.filter fun j => x j = ell i).card = k i) := by
        have := h_card i
        rw [h_labels_eq i] at this
        simpa [Finset.mem_singleton] using this
      have hsum_filter : (∑ j : Fin (r + 1), (if x j = ell i then ell i else 0)) = 
          Finset.sum (Finset.univ.filter fun j => x j = ell i) (fun _ => ell i) :=
        (Finset.sum_filter (s := Finset.univ) (p := fun j => x j = ell i) (f := fun _ => ell i)).symm
      rw [hsum_filter]
      have hcard_sum : Finset.sum (Finset.univ.filter fun j => x j = ell i) (fun _ => ell i) = 
          (((Finset.univ.filter fun j => x j = ell i).card : F) • ell i) := by
        simp
      rw [hcard_sum]
      simp [hcard]
    have h_total : (∑ j : Fin (r + 1), x j) = 0 := by
      calc
        (∑ j : Fin (r + 1), x j) = (∑ j : Fin (r + 1), ∑ i : Fin s, (if x j = ell i then ell i else 0)) :=
          Finset.sum_congr rfl (fun j _ => hx_val j)
        _ = (∑ i : Fin s, ∑ j : Fin (r + 1), (if x j = ell i then ell i else 0)) := by
          rw [Finset.sum_comm]
        _ = (∑ i : Fin s, (k i • ell i)) :=
          Finset.sum_congr rfl (fun i _ => h_inner i)
        _ = 0 := hsum_total
    exact h_total
  have h_second : LinearRank (FullProfileFamily L (r + 1) k) ≤ r := by
    let C := FullProfileFamily L (r + 1) k
    have h_span_le_ker : Submodule.span F (C.columns : Set (Fin C.rowCount → F)) ≤ LinearMap.ker σ := by
      apply Submodule.span_le.mpr
      intro x hx
      have hsumzero : ∑ j : Fin C.rowCount, x j = 0 := by
        simpa using h_first x hx
      have hker : σ x = 0 := by
        rw [hσ_apply x]
        simpa using hsumzero
      exact hker
    have h_finrank_ker : Module.finrank F (LinearMap.ker σ) = r := by
      have h_range_finrank : Module.finrank F (LinearMap.range σ) = 1 := by
        have h_finrank_target : Module.finrank F F = 1 := by simp
        have h_range_le : Module.finrank F (LinearMap.range σ) ≤ 1 := by
          simpa [h_finrank_target] using (LinearMap.range σ).finrank_le
        have h_range_pos : 0 < Module.finrank F (LinearMap.range σ) := by
          by_contra hle
          have hzero : Module.finrank F (LinearMap.range σ) = 0 := by omega
          have h_eq_bot : LinearMap.range σ = ⊥ := Submodule.finrank_eq_zero.mp hzero
          have hσ_zero : σ = 0 := by
            apply LinearMap.ext
            intro x
            have : σ x ∈ (⊥ : Submodule F F) := by
              rw [← h_eq_bot]
              exact LinearMap.mem_range.mpr ⟨x, rfl⟩
            simpa using this
          exact hσ_ne_zero hσ_zero
        omega
      have h_finrank_total : Module.finrank F (Fin (r+1) → F) = r + 1 := by simp
      have h := LinearMap.finrank_range_add_finrank_ker σ
      omega
    have h_finrank_span : Module.finrank F (Submodule.span F (C.columns : Set (Fin C.rowCount → F))) ≤ r := by
      calc
        Module.finrank F (Submodule.span F (C.columns : Set (Fin C.rowCount → F))) ≤ 
            Module.finrank F (LinearMap.ker σ) := Submodule.finrank_mono h_span_le_ker
        _ = r := h_finrank_ker
    simpa [LinearRank, C] using h_finrank_span
  exact And.intro h_first h_second