import Tablet.CoordinateCountProjection
import Tablet.CoordinateRestriction
import Tablet.ExactCoWeightCount
import Tablet.LengthMonotonicity
import Tablet.LinearRank
import Tablet.WeightExtremal
import Mathlib.Data.Set.Card.Arithmetic

-- [TABLET NODE: WeightIdealEquality]
theorem WeightIdealEquality (F : Type) [Field F] [Fintype F]
    (r k : Nat) :
    WeightExtremal F r {i | i ≤ k} =
      ∑ i ∈ Finset.range (k + 1),
        r.choose i * (Fintype.card F - 1) ^ i := by
-- BODY
  classical
  let bound :=
    ∑ i ∈ Finset.range (k + 1),
      r.choose i * (Fintype.card F - 1) ^ i
  have exact_weight_count (n i : Nat) :
      Set.ncard {x : Fin n → F | (Function.support x).ncard = i} =
        n.choose i * (Fintype.card F - 1) ^ i := by
    have support_card (x : Fin n → F) :
        (Function.support x).ncard =
          (Finset.univ.filter fun j => x j ≠ 0).card := by
      rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
      apply congrArg Finset.card
      ext j
      simp [Function.mem_support]
    have weight_coweight (x : Fin n → F) :
        CoWeight x + (Function.support x).ncard = n := by
      rw [support_card]
      unfold CoWeight
      simpa using
        (Finset.card_filter_add_card_filter_not
          (s := Finset.univ) (fun j : Fin n => x j = 0))
    by_cases hin : i ≤ n
    · have layer_eq :
          {x : Fin n → F | (Function.support x).ncard = i} =
            {x : Fin n → F | CoWeight x = n - i} := by
        ext x
        simp only [Set.mem_setOf_eq]
        have hx := weight_coweight x
        omega
      rw [layer_eq, ExactCoWeightCount F n (n - i)]
      rw [Nat.choose_symm hin, Nat.sub_sub_self hin]
    · have hni : n < i := Nat.lt_of_not_ge hin
      have layer_empty :
          {x : Fin n → F | (Function.support x).ncard = i} = ∅ := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        intro hx
        have hsum := weight_coweight x
        omega
      rw [layer_empty, Set.ncard_empty, Nat.choose_eq_zero_of_lt hni,
        zero_mul]
  have count_weight_le (n j : Nat) :
      Set.ncard {x : Fin n → F | (Function.support x).ncard ≤ j} =
        ∑ i ∈ Finset.range (j + 1),
          n.choose i * (Fintype.card F - 1) ^ i := by
    have h_union :
        {x : Fin n → F | (Function.support x).ncard ≤ j} =
          ⋃ i : Fin (j + 1),
            {x : Fin n → F | (Function.support x).ncard = i} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · intro hx
        exact ⟨⟨(Function.support x).ncard, Nat.lt_succ_iff.mpr hx⟩, rfl⟩
      · rintro ⟨i, hi⟩
        rw [hi]
        exact Nat.le_of_lt_succ i.isLt
    have h_disjoint :
        Pairwise fun i j : Fin (j + 1) =>
          Disjoint
            {x : Fin n → F | (Function.support x).ncard = i}
            {x : Fin n → F | (Function.support x).ncard = j} := by
      intro i j hij
      rw [Set.disjoint_left]
      intro x hxi hxj
      simp only [Set.mem_setOf_eq] at hxi hxj
      apply hij
      apply Fin.ext
      exact hxi.symm.trans hxj
    rw [h_union, Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) h_disjoint]
    simp_rw [exact_weight_count n]
    rw [finsum_eq_sum_of_fintype]
    exact Fin.sum_univ_eq_sum_range
      (fun i : Nat => n.choose i * (Fintype.card F - 1) ^ i) (j + 1)
  let emptyLabels : LabelFamily F 0 :=
    { labels := fun i => Fin.elim0 i
      nonempty := fun i => Fin.elim0 i
      zero_not_mem := fun i => Fin.elim0 i
      pairwise_disjoint := fun {i} _ _ => Fin.elim0 i }
  have length_mono {a b : Nat} (hab : a ≤ b) :
      Set.ncard {x : Fin a → F | (Function.support x).ncard ≤ k} ≤
        Set.ncard {x : Fin b → F | (Function.support x).ncard ≤ k} := by
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hab ih =>
        exact ih.trans
          ((LengthMonotonicity emptyLabels ∅ b F k).2.1)
  have upper :
      ∀ m ∈ AttainableCardinalities (LinearRank (F := F))
        (fun _ x => (Function.support x).ncard ∈ {i | i ≤ k}) r,
        m ≤ bound := by
    intro m hm
    rcases hm with ⟨C, hCrank, hCweight, hCcard⟩
    obtain ⟨f, hf, hspan⟩ := CoordinateRestriction C
    let project : (Fin C.rowCount → F) → (Fin (LinearRank C) → F) :=
      fun x i => x (f i)
    have hproject_inj :
        Set.InjOn project (C.columns : Set (Fin C.rowCount → F)) := by
      intro x hx y hy hxy
      have hxspan :
          x ∈ Submodule.span F (C.columns : Set (Fin C.rowCount → F)) :=
        Submodule.subset_span hx
      have hyspan :
          y ∈ Submodule.span F (C.columns : Set (Fin C.rowCount → F)) :=
        Submodule.subset_span hy
      have hsub :
          (⟨x, hxspan⟩ :
              Submodule.span F (C.columns : Set (Fin C.rowCount → F))) =
            ⟨y, hyspan⟩ := by
        apply hspan
        exact hxy
      exact congrArg Subtype.val hsub
    have hproject_subset :
        project '' (C.columns : Set (Fin C.rowCount → F)) ⊆
          {x : Fin (LinearRank C) → F |
            (Function.support x).ncard ≤ k} := by
      rintro _ ⟨x, hx, rfl⟩
      exact (CoordinateCountProjection f hf x).1.trans (hCweight x hx)
    calc
      m = C.columns.card := hCcard.symm
      _ = (C.columns : Set (Fin C.rowCount → F)).ncard := by simp
      _ = (project '' (C.columns : Set (Fin C.rowCount → F))).ncard :=
        hproject_inj.ncard_image.symm
      _ ≤ Set.ncard
          {x : Fin (LinearRank C) → F |
            (Function.support x).ncard ≤ k} :=
        Set.ncard_le_ncard hproject_subset (Set.toFinite _)
      _ ≤ Set.ncard
          {x : Fin r → F | (Function.support x).ncard ≤ k} :=
        length_mono hCrank
      _ = bound := by
        exact count_weight_le r k
  have attained :
      bound ∈ AttainableCardinalities (LinearRank (F := F))
        (fun _ x => (Function.support x).ncard ∈ {i | i ≤ k}) r := by
    let C : VectorFamily F :=
      { rowCount := r
        columns := Finset.univ.filter fun x : Fin r → F =>
          (Function.support x).ncard ≤ k }
    refine ⟨C, ?_, ?_, ?_⟩
    · change Module.finrank F
          (Submodule.span F
            (C.columns : Set (Fin C.rowCount → F))) ≤ r
      calc
        Module.finrank F
            (Submodule.span F
              (C.columns : Set (Fin C.rowCount → F))) ≤
            Module.finrank F (Fin r → F) :=
          Submodule.finrank_le _
        _ = r := Module.finrank_fin_fun F
    · intro x hx
      simpa [C] using hx
    · change
        (Finset.univ.filter fun x : Fin r → F =>
          (Function.support x).ncard ≤ k).card = bound
      rw [← Set.ncard_coe_finset]
      simpa [bound] using count_weight_le r k
  unfold WeightExtremal
  apply le_antisymm
  · apply upper
    exact Nat.sSup_mem ⟨bound, attained⟩ ⟨bound, upper⟩
  · exact le_csSup ⟨bound, upper⟩ attained
