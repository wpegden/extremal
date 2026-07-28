import Tablet.ExactProfileCount
import Tablet.ExactProfileUnique
import Tablet.FullProfileFamily
import Tablet.FullProfileUnionFamily
import Tablet.IsProfileUnion

-- [TABLET NODE: FullProfileUnionCount]
theorem FullProfileUnionCount
    {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (n : Nat) (S : Finset (Fin s → Nat)) :
    (∀ x, x ∈ (FullProfileUnionFamily L n S).columns ↔
      IsProfileUnion L (↑S : Set (Fin s → Nat)) x) ∧
      (FullProfileUnionFamily L n S).columns.card =
        ∑ k ∈ S, ProfileMultinomial n k * LabelProduct L k := by
-- BODY
  classical
  have hfull (k : Fin s → Nat) (x : Fin n → F) :
      x ∈ (FullProfileFamily L n k).columns ↔ IsProfile L k x := by
    change
      x ∈
          (Fintype.piFinset fun _ : Fin n =>
            insert 0 (Finset.univ.biUnion fun i => L.labels i)).filter
              (fun x => IsProfile L k x) ↔
        IsProfile L k x
    rw [Finset.mem_filter]
    constructor
    · exact fun hx => hx.2
    · intro hx
      refine ⟨Fintype.mem_piFinset.2 (fun j => ?_), hx⟩
      rcases hx.2 j with hj | ⟨i, hi⟩
      · simp [hj]
      · rw [Finset.mem_insert]
        exact Or.inr (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hi⟩)
  constructor
  · intro x
    change
      (x ∈ S.biUnion fun k => (FullProfileFamily L n k).columns) ↔
        ∃ k, k ∈ S ∧ IsProfile L k x
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨k, hkS, hx⟩
      exact ⟨k, hkS, (hfull k x).1 hx⟩
    · rintro ⟨k, hkS, hx⟩
      exact ⟨k, hkS, (hfull k x).2 hx⟩
  · rw [FullProfileUnionFamily, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro k hk
      change
        ((Fintype.piFinset fun _ : Fin n =>
          insert 0 (Finset.univ.biUnion fun i => L.labels i)).filter
            (fun x => IsProfile L k x)).card =
          ProfileMultinomial n k * LabelProduct L k
      rw [← Set.ncard_coe_finset]
      have hset :
          (↑((Fintype.piFinset fun _ : Fin n =>
            insert 0 (Finset.univ.biUnion fun i => L.labels i)).filter
              (fun x => IsProfile L k x)) : Set (Fin n → F)) =
            {x | IsProfile L k x} := by
        ext x
        exact hfull k x
      rw [hset, ExactProfileCount]
    · intro k hk h hh hne
      apply Finset.disjoint_left.2
      intro x hxk hxh
      have hxk' : IsProfile L k x := (hfull k x).1 hxk
      have hxh' : IsProfile L h x := (hfull h x).1 hxh
      exact hne (ExactProfileUnique L hxk' hxh')
