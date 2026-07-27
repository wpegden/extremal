import Tablet.ExactProfileUnique
import Tablet.IsProfileUnion
import Tablet.LinearRank
import Tablet.ProfilePart

-- [TABLET NODE: ProfilePartPartition]
theorem ProfilePartPartition
    {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (S : Finset (Fin s → Nat))
    (C : VectorFamily F)
    (hadmissible :
      ∀ x ∈ C.columns, IsProfileUnion L (↑S : Set (Fin s → Nat)) x) :
    (∀ k ∈ S,
        (ProfilePart L k C).rowCount = C.rowCount ∧
          ∀ x, x ∈ (ProfilePart L k C).columns ↔
            x ∈ C.columns ∧ IsProfile L k x) ∧
      (∀ k ∈ S,
        LinearRank (ProfilePart L k C) ≤ LinearRank C) ∧
      (∀ k ∈ S, ∀ h ∈ S, k ≠ h →
        Disjoint (ProfilePart L k C).columns
          (ProfilePart L h C).columns) ∧
      (∀ x, x ∈ C.columns ↔
        ∃ k ∈ S, x ∈ (ProfilePart L k C).columns) ∧
      C.columns.card =
        ∑ k ∈ S, (ProfilePart L k C).columns.card := by
-- BODY
  classical
  have h_rowcount : ∀ k ∈ S, (ProfilePart L k C).rowCount = C.rowCount := by
    intro k hk
    unfold ProfilePart; rfl
  have h_mem_iff : ∀ k ∈ S, ∀ x, x ∈ (ProfilePart L k C).columns ↔ x ∈ C.columns ∧ IsProfile L k x := by
    intro k hk x
    unfold ProfilePart
    simp [Finset.mem_filter]
  have h_rank_le : ∀ k ∈ S, LinearRank (ProfilePart L k C) ≤ LinearRank C := by
    intro k hk
    unfold LinearRank ProfilePart
    have h_subset : (C.columns.filter fun x => IsProfile L k x) ⊆ C.columns :=
      Finset.filter_subset _ _
    have h_span_subset : Submodule.span F ((C.columns.filter fun x => IsProfile L k x) : Set (Fin C.rowCount → F)) ≤
        Submodule.span F (C.columns : Set (Fin C.rowCount → F)) :=
      Submodule.span_mono (by
        intro y hy
        exact h_subset hy)
    exact Submodule.finrank_mono h_span_subset
  have h_disjoint : ∀ k ∈ S, ∀ h ∈ S, k ≠ h → Disjoint (ProfilePart L k C).columns (ProfilePart L h C).columns := by
    intro k hk h hh hne
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne_empty
    have hne_nonempty : ((ProfilePart L k C).columns ∩ (ProfilePart L h C).columns).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      exact hne_empty
    obtain ⟨x, hx⟩ := hne_nonempty
    rcases Finset.mem_inter.mp hx with ⟨hxk, hxh⟩
    have hk_profile : IsProfile L k x := ((h_mem_iff k hk x).mp hxk).2
    have hh_profile : IsProfile L h x := ((h_mem_iff h hh x).mp hxh).2
    have h_eq : k = h := ExactProfileUnique L hk_profile hh_profile
    exact hne h_eq
  have h_cover : ∀ x, x ∈ C.columns ↔ ∃ k ∈ S, x ∈ (ProfilePart L k C).columns := by
    intro x
    constructor
    · intro hx
      have h_union := hadmissible x hx
      rcases h_union with ⟨k, hk, hx_profile⟩
      refine ⟨k, hk, ?_⟩
      exact ((h_mem_iff k hk x).mpr ⟨hx, hx_profile⟩)
    · intro ⟨k, hk, hx_mem⟩
      exact ((h_mem_iff k hk x).mp hx_mem).1
  have h_card : C.columns.card = ∑ k ∈ S, (ProfilePart L k C).columns.card := by
    -- The key insight: we can avoid the type issue by using `calc` with `Finset.card_biUnion`
    -- but we need to work with the unfolded ProfilePart
    -- Let's use `simpa [ProfilePart]` to rewrite the goal
    simpa [ProfilePart] using
      calc
        C.columns.card = (S.biUnion (fun k => C.columns.filter fun x => IsProfile L k x)).card := by
          apply congrArg Finset.card
          ext x
          constructor
          · intro hx
            have h_union := hadmissible x hx
            rcases h_union with ⟨k, hk, hx_profile⟩
            apply Finset.mem_biUnion.mpr
            exact ⟨k, hk, Finset.mem_filter.mpr ⟨hx, hx_profile⟩⟩
          · intro hx
            rcases Finset.mem_biUnion.mp hx with ⟨k, hk, hx_mem⟩
            exact (Finset.mem_filter.mp hx_mem).1
        _ = ∑ k ∈ S, (C.columns.filter fun x => IsProfile L k x).card := by
          apply Finset.card_biUnion
          intro k hk h hh hne
          have h_disjoint' := h_disjoint k hk h hh hne
          unfold ProfilePart at h_disjoint'
          -- h_disjoint' : Disjoint (C.columns.filter ...) (C.columns.filter ...)
          -- Goal: Set.PairwiseDisjoint (S : Set (Fin s → Nat)) (fun k => C.columns.filter fun x => IsProfile L k x)
          simpa using h_disjoint'
  have h1 : ∀ k ∈ S, (ProfilePart L k C).rowCount = C.rowCount ∧ ∀ x, x ∈ (ProfilePart L k C).columns ↔ x ∈ C.columns ∧ IsProfile L k x := by
    intro k hk
    exact And.intro (h_rowcount k hk) (h_mem_iff k hk)
  refine ⟨h1, h_rank_le, h_disjoint, h_cover, h_card⟩