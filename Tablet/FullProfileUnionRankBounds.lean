import Tablet.FullProfileFamily
import Tablet.FullProfileUnionFamily
import Tablet.IsShiftedProfile
import Tablet.LinearRank
import Tablet.ShiftedFullProfileRankBound
import Tablet.ZeroProfileIff

-- [TABLET NODE: FullProfileUnionRankBounds]
theorem FullProfileUnionRankBounds
    {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (S : Finset (Fin s → Nat)) (r : Nat) :
    LinearRank (FullProfileUnionFamily L r S) ≤ r ∧
      ((∀ k ∈ S.erase 0, IsShiftedProfile L k) →
        (∀ x ∈ (FullProfileUnionFamily L (r + 1) S).columns,
          ∑ j, x j = 0) ∧
        LinearRank (FullProfileUnionFamily L (r + 1) S) ≤ r) := by
-- BODY
  classical
  have h_first : LinearRank (FullProfileUnionFamily L r S) ≤ r := by
    dsimp [LinearRank]
    let n := (FullProfileUnionFamily L r S).rowCount
    have hn : n = r := by
      simp [n, FullProfileUnionFamily]
    have h_ambient : Module.finrank F (Fin n → F) = n := by
      simp [n]
    have h_top : Module.finrank F (⊤ : Submodule F (Fin n → F)) = n := by
      rw [finrank_top, h_ambient]
    have h_le : Submodule.span F ((FullProfileUnionFamily L r S).columns : Set (Fin n → F)) ≤ ⊤ :=
      Submodule.span_le.mpr (fun x hx => Submodule.mem_top)
    have h_finrank_le : Module.finrank F (Submodule.span F ((FullProfileUnionFamily L r S).columns : Set (Fin n → F))) ≤
        Module.finrank F (⊤ : Submodule F (Fin n → F)) :=
      Submodule.finrank_mono h_le
    rw [h_top] at h_finrank_le
    apply le_trans h_finrank_le
    rw [hn]
  have h_second : (∀ k ∈ S.erase 0, IsShiftedProfile L k) →
      (∀ x ∈ (FullProfileUnionFamily L (r + 1) S).columns,
        ∑ j, x j = 0) ∧
      LinearRank (FullProfileUnionFamily L (r + 1) S) ≤ r := by
    intro h_shifted
    have h_sum_zero : ∀ x ∈ (FullProfileUnionFamily L (r + 1) S).columns, ∑ j : Fin (r + 1), x j = 0 := by
      intro x hx
      dsimp [FullProfileUnionFamily] at hx
      rcases Finset.mem_biUnion.mp hx with ⟨k, hkS, hx'⟩
      by_cases hkzero : k = 0
      · subst hkzero
        dsimp [FullProfileFamily] at hx'
        rcases Finset.mem_filter.mp hx' with ⟨_, hprofile⟩
        have hxzero : x = 0 := (ZeroProfileIff L x).mp hprofile
        subst hxzero
        exact Finset.sum_const_zero
      · have hk_erase : k ∈ S.erase 0 :=
          Finset.mem_erase.mpr ⟨hkzero, hkS⟩
        have h_shifted_k : IsShiftedProfile L k := h_shifted k hk_erase
        rcases ShiftedFullProfileRankBound L r k h_shifted_k with ⟨h_sum_k, _⟩
        exact h_sum_k x hx'
    have h_rank : LinearRank (FullProfileUnionFamily L (r + 1) S) ≤ r := by
      let σ : (Fin (r + 1) → F) →ₗ[F] F :=
        { toFun := fun x => ∑ j : Fin (r + 1), x j
          map_add' := fun x y => Finset.sum_add_distrib
          map_smul' := fun c x => by
            simp [Finset.mul_sum] }
      have hσ_apply : ∀ x : Fin (r + 1) → F, σ x = ∑ j : Fin (r + 1), x j := by
        intro x; rfl
      have hσ_ne_zero : σ ≠ 0 := by
        intro h
        have h0 : σ (fun j => if j = (0 : Fin (r + 1)) then (1 : F) else (0 : F)) = 0 := by
          rw [h, LinearMap.zero_apply]
        have h1 : σ (fun j => if j = (0 : Fin (r + 1)) then (1 : F) else (0 : F)) = 1 := by
          dsimp [σ]
          apply Finset.sum_eq_single (0 : Fin (r + 1))
          · intro b _ hb
            simp [hb]
          · intro h
            exfalso
            exact h (Finset.mem_univ _)
        rw [h1] at h0
        exact one_ne_zero h0
      have h_span_le_ker : Submodule.span F ((S.biUnion fun k => (FullProfileFamily L (r + 1) k).columns : Finset (Fin (r + 1) → F)) : Set (Fin (r + 1) → F)) ≤ LinearMap.ker σ := by
        apply Submodule.span_le.mpr
        intro x hx
        have hsumzero : ∑ j : Fin (r + 1), x j = 0 := by
          have hx' : x ∈ (FullProfileUnionFamily L (r + 1) S).columns := by
            dsimp [FullProfileUnionFamily]
            exact hx
          exact h_sum_zero x hx'
        have hker : σ x = 0 := by
          rw [hσ_apply x]
          exact hsumzero
        exact hker
      have h_finrank_ker : Module.finrank F (LinearMap.ker σ) = r := by
        have h_range_finrank : Module.finrank F (LinearMap.range σ) = 1 := by
          have h_finrank_target : Module.finrank F F = 1 := Module.finrank_self F
          have h_range_le : Module.finrank F (LinearMap.range σ) ≤ 1 :=
            (LinearMap.range σ).finrank_le.trans (by rw [h_finrank_target])
          have h_range_pos : 0 < Module.finrank F (LinearMap.range σ) := by
            by_contra hle
            have hzero : Module.finrank F (LinearMap.range σ) = 0 := by omega
            have h_eq_bot : LinearMap.range σ = ⊥ := Submodule.finrank_eq_zero.mp hzero
            have hσ_zero : σ = 0 := by
              apply LinearMap.ext
              intro x
              have hmem : σ x ∈ (⊥ : Submodule F F) := by
                rw [← h_eq_bot]
                exact LinearMap.mem_range.mpr ⟨x, rfl⟩
              exact (Submodule.mem_bot (R := F) (M := F)).mp hmem
            exact hσ_ne_zero hσ_zero
          omega
        have h_finrank_total : Module.finrank F (Fin (r+1) → F) = r + 1 := by
          rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
        have h := LinearMap.finrank_range_add_finrank_ker σ
        omega
      -- Use `let C := ...` and `dsimp [C, FullProfileUnionFamily]` to expand both rowCount and columns
      let C := FullProfileUnionFamily L (r + 1) S
      dsimp [LinearRank, C, FullProfileUnionFamily]
      -- Now the goal is: Module.finrank F (Submodule.span F ((S.biUnion fun k => (FullProfileFamily L (r + 1) k).columns : Finset (Fin (r + 1) → F)) : Set (Fin (r + 1) → F))) ≤ r
      calc
        Module.finrank F (Submodule.span F ((S.biUnion fun k => (FullProfileFamily L (r + 1) k).columns : Finset (Fin (r + 1) → F)) : Set (Fin (r + 1) → F))) ≤
            Module.finrank F (LinearMap.ker σ) := Submodule.finrank_mono h_span_le_ker
        _ = r := h_finrank_ker
    exact And.intro h_sum_zero h_rank
  exact And.intro h_first h_second