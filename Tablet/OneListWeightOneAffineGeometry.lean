import Tablet.AffineRank
import Tablet.IsProfile
import Tablet.LabelFamily
import Tablet.SupportRows

set_option maxHeartbeats 1000000

-- [TABLET NODE: OneListWeightOneAffineGeometry]
theorem OneListWeightOneAffineGeometry {F : Type} [Field F]
    (L : LabelFamily F 1) (k : Fin 1 → Nat) (C : VectorFamily F)
    (hsum : ∑ i, k i = 1)
    (hprofile : ∀ x ∈ C.columns, IsProfile L k x) :
    (SupportRows C).card ≤ C.columns.card ∧
      C.columns.card ≤ (L.labels 0).card * (SupportRows C).card ∧
      ((SupportRows C).card = C.columns.card →
        AffineRank C = C.columns.card) ∧
      ((SupportRows C).card < C.columns.card →
        (SupportRows C).card + 1 ≤ AffineRank C) := by
-- BODY
  classical
  let supp (x : Fin C.rowCount → F) : Finset (Fin C.rowCount) :=
    Finset.univ.filter fun p => x p ≠ 0
  have support_card (x : Fin C.rowCount → F) (hx : x ∈ C.columns) :
      (supp x).card = 1 := by
    have hpoint (p : Fin C.rowCount) :
        (if x p ≠ 0 then 1 else 0) =
          ∑ i, if x p ∈ L.labels i then 1 else 0 := by
      rcases (hprofile x hx).2 p with hzero | ⟨i, hi⟩
      · simp [hzero, L.zero_not_mem]
      · have hne : x p ≠ 0 := by
          intro hzero
          exact L.zero_not_mem i (hzero ▸ hi)
        rw [if_pos hne]
        symm
        have hi0 : i = 0 := Fin.eq_zero i
        subst i
        rw [Fin.sum_univ_one]
        simp [hi]
    calc
      (supp x).card = ∑ p, if x p ≠ 0 then 1 else 0 := by
        simp [supp, Finset.card_filter]
      _ = ∑ p, ∑ i, if x p ∈ L.labels i then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        exact hpoint p
      _ = ∑ i, ∑ p, if x p ∈ L.labels i then 1 else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ i, k i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.sum_filter]
        simpa using (hprofile x hx).1 i
      _ = 1 := hsum
  let rowOf (x : Fin C.rowCount → F) (hx : x ∈ C.columns) :
      Fin C.rowCount :=
    Classical.choose (Finset.card_eq_one.mp (support_card x hx))
  have supp_eq (x : Fin C.rowCount → F) (hx : x ∈ C.columns) :
      supp x = {rowOf x hx} :=
    Classical.choose_spec (Finset.card_eq_one.mp (support_card x hx))
  have row_mem (x : Fin C.rowCount → F) (hx : x ∈ C.columns) :
      x (rowOf x hx) ≠ 0 := by
    have : rowOf x hx ∈ supp x := by rw [supp_eq x hx]; simp
    simpa [supp] using this
  have zero_off (x : Fin C.rowCount → F) (hx : x ∈ C.columns)
      (q : Fin C.rowCount) (hq : q ≠ rowOf x hx) :
      x q = 0 := by
    by_contra hne
    have hmem : q ∈ supp x := by simp [supp, hne]
    rw [supp_eq x hx] at hmem
    exact hq (by simpa using hmem)
  have row_label (x : Fin C.rowCount → F) (hx : x ∈ C.columns) :
      x (rowOf x hx) ∈ L.labels 0 := by
    rcases (hprofile x hx).2 (rowOf x hx) with hzero | ⟨i, hi⟩
    · exact (row_mem x hx hzero).elim
    · simpa [show i = 0 by exact Fin.eq_zero i] using hi
  have same_row_value_inj :
      ∀ x (hx : x ∈ C.columns) y (hy : y ∈ C.columns),
        rowOf x hx = rowOf y hy →
        x (rowOf x hx) = y (rowOf y hy) → x = y := by
    intro x hx y hy hrow hval
    funext q
    by_cases hq : q = rowOf x hx
    · subst q
      simpa [hrow] using hval
    · rw [zero_off x hx q hq]
      symm
      apply zero_off y hy q
      intro hqy
      exact hq (hqy.trans hrow.symm)
  let rowMap : {x // x ∈ C.columns} →
      {p // p ∈ SupportRows C} :=
    fun x => ⟨rowOf x.1 x.2, by
      simp only [SupportRows, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨x.1, x.2, row_mem x.1 x.2⟩⟩
  have rowMap_surj : Function.Surjective rowMap := by
    rintro ⟨p, hp⟩
    simp only [SupportRows, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp
    obtain ⟨x, hx, hxp⟩ := hp
    have hmem : p ∈ supp x := by simp [supp, hxp]
    rw [supp_eq x hx] at hmem
    have hp_eq : p = rowOf x hx := by simpa using hmem
    refine ⟨⟨x, hx⟩, ?_⟩
    apply Subtype.ext
    exact hp_eq.symm
  have hcard_bound :
      C.columns.card ≤ (L.labels 0).card * (SupportRows C).card := by
    let target : Finset (Fin C.rowCount × F) :=
      (SupportRows C).product (L.labels 0)
    let enc : {x // x ∈ C.columns} → {z // z ∈ target} :=
      fun x => ⟨(rowOf x.1 x.2, x.1 (rowOf x.1 x.2)), by
        exact Finset.mem_product.mpr ⟨by
          simp only [SupportRows, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact ⟨x.1, x.2, row_mem x.1 x.2⟩,
          row_label x.1 x.2⟩⟩
    have hinj : Function.Injective enc := by
      intro x y hxy
      apply Subtype.ext
      apply same_row_value_inj x.1 x.2 y.1 y.2
      · exact congrArg (fun z => z.1.1) hxy
      · exact congrArg (fun z => z.1.2) hxy
    calc
      C.columns.card ≤ target.card := by
        simpa using Fintype.card_le_of_injective enc hinj
      _ = (SupportRows C).card * (L.labels 0).card := by
        simp [target]
      _ = (L.labels 0).card * (SupportRows C).card := Nat.mul_comm _ _
  have hsupport_le :
      (SupportRows C).card ≤ C.columns.card := by
    simpa using Fintype.card_le_of_surjective rowMap rowMap_surj
  have rank_eq_of_row_inj
      (hinj : Function.Injective rowMap) :
      AffineRank C = C.columns.card := by
    let b : {x // x ∈ C.columns} → F × (Fin C.rowCount → F) :=
      fun x => ((1 : F), x.1)
    have hb : LinearIndependent F b := by
      rw [Fintype.linearIndependent_iff]
      intro g hrel x
      have hcoord :=
        congrArg
          (fun z : F × (Fin C.rowCount → F) =>
            z.2 (rowOf x.1 x.2)) hrel
      have hcoord' :
          (∑ y, g y * y.1 (rowOf x.1 x.2)) = 0 := by
        simpa only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Prod.snd_zero, Pi.zero_apply, b]
          using hcoord
      rw [Finset.sum_eq_single x] at hcoord'
      · exact (mul_eq_zero.mp hcoord').resolve_right (row_mem x.1 x.2)
      · intro y _ hyx
        have hyzero : y.1 (rowOf x.1 x.2) = 0 := by
          apply zero_off y.1 y.2
          intro hrows
          apply hyx
          apply hinj
          apply Subtype.ext
          exact hrows.symm
        simp [hyzero]
      · simp
    have hrange :
        Set.range b =
          (fun x : Fin C.rowCount → F => ((1 : F), x)) ''
            (C.columns : Set (Fin C.rowCount → F)) := by
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨x.1, x.2, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, hx⟩, rfl⟩
    unfold AffineRank
    rw [← hrange, finrank_span_eq_card hb]
    simp
  have hrank_equal :
      (SupportRows C).card = C.columns.card →
        AffineRank C = C.columns.card := by
    intro hcard
    apply rank_eq_of_row_inj
    exact (Fintype.bijective_iff_surjective_and_card rowMap).mpr
      ⟨rowMap_surj, by simpa [hcard]⟩ |>.1
  have hrank_extra :
      (SupportRows C).card < C.columns.card →
        (SupportRows C).card + 1 ≤ AffineRank C := by
    intro hcard
    have hnotinj : ¬Function.Injective rowMap := by
      intro hinj
      have hle := Fintype.card_le_of_injective rowMap hinj
      have hle' : C.columns.card ≤ (SupportRows C).card := by simpa using hle
      exact (not_le_of_gt hcard) hle'
    rw [Function.Injective] at hnotinj
    push Not at hnotinj
    obtain ⟨x, y, hxyrow, hxy⟩ := hnotinj
    let p : {q // q ∈ SupportRows C} := rowMap x
    have hyp : rowMap y = p := hxyrow.symm
    have hvalne :
        x.1 (rowOf x.1 x.2) ≠ y.1 (rowOf y.1 y.2) := by
      intro hval
      apply hxy
      apply Subtype.ext
      exact same_row_value_inj x.1 x.2 y.1 y.2
        (congrArg Subtype.val hxyrow) hval
    let colOf : {q // q ∈ SupportRows C} →
        {z // z ∈ C.columns} :=
      fun q => Classical.choose (rowMap_surj q)
    have colOf_row (q : {q // q ∈ SupportRows C}) :
        rowMap (colOf q) = q :=
      Classical.choose_spec (rowMap_surj q)
    let baseAtP : {z // z ∈ C.columns} := colOf p
    let extra : {z // z ∈ C.columns} :=
      if x = baseAtP then y else x
    have hextra_row : rowMap extra = p := by
      by_cases hxbase : x = baseAtP
      · simp [extra, hxbase, hyp]
      · simp [extra, hxbase, p]
    have hextra_ne : extra ≠ baseAtP := by
      by_cases hxbase : x = baseAtP
      · simp only [extra, if_pos hxbase]
        intro hybase
        apply hxy
        exact hxbase.trans hybase.symm
      · simp only [extra, if_neg hxbase]
        exact hxbase
    have hextra_val_ne :
        extra.1 (rowOf extra.1 extra.2) ≠
          baseAtP.1 (rowOf baseAtP.1 baseAtP.2) := by
      intro hval
      apply hextra_ne
      apply Subtype.ext
      apply same_row_value_inj extra.1 extra.2 baseAtP.1 baseAtP.2
      · exact congrArg Subtype.val (hextra_row.trans (colOf_row p).symm)
      · exact hval
    let b : Option {q // q ∈ SupportRows C} →
        F × (Fin C.rowCount → F)
      | none => ((1 : F), extra.1)
      | some q => ((1 : F), (colOf q).1)
    have hb : LinearIndependent F b := by
      rw [Fintype.linearIndependent_iff]
      intro g hrel idx
      have coord_eq (q : {q // q ∈ SupportRows C}) :
          (∑ z, g z * (b z).2 q.1) = 0 := by
        have hc := congrArg
          (fun z : F × (Fin C.rowCount → F) => z.2 q.1) hrel
        simpa only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Prod.snd_zero, Pi.zero_apply]
          using hc
      have leading_eq : ∑ z, g z = 0 := by
        have hc := congrArg (fun z : F × (Fin C.rowCount → F) => z.1) hrel
        have hc' : ∑ z, g z * (b z).1 = 0 := by
          simpa only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul,
            Prod.fst_zero] using hc
        have hbfirst (z : Option {q // q ∈ SupportRows C}) :
            (b z).1 = 1 := by
          cases z <;> rfl
        simpa only [hbfirst, mul_one] using hc'
      have hsome_zero (q : {q // q ∈ SupportRows C}) (hqp : q ≠ p) :
          g (some q) = 0 := by
        have hc := coord_eq q
        rw [Finset.sum_eq_single (some q)] at hc
        · have hqrow := congrArg Subtype.val (colOf_row q)
          have hnonzero : (b (some q)).2 q.1 ≠ 0 := by
            dsimp [b]
            rw [show q.1 = rowOf (colOf q).1 (colOf q).2 by
              simpa [rowMap] using hqrow.symm]
            exact row_mem _ (colOf q).2
          exact (mul_eq_zero.mp hc).resolve_right hnonzero
        · intro z _ hz
          cases z with
          | none =>
              have hzq : extra.1 q.1 = 0 := by
                apply zero_off extra.1 extra.2
                intro heq
                apply hqp
                apply Subtype.ext
                have herow := congrArg Subtype.val hextra_row
                exact heq.trans (by simpa [rowMap] using herow)
              simp [b, hzq]
          | some q' =>
              have hq' : q' ≠ q := by
                intro heq
                exact hz (congrArg some heq)
              have hzq : (colOf q').1 q.1 = 0 := by
                apply zero_off (colOf q').1 (colOf q').2
                intro heq
                apply hq'
                apply Subtype.ext
                have h1 := congrArg Subtype.val (colOf_row q')
                exact (heq.trans (by simpa [rowMap] using h1)).symm
              simp [b, hzq]
        · simp
      have hlead_two :
          g none + g (some p) = 0 := by
        rw [Fintype.sum_option] at leading_eq
        rw [Finset.sum_eq_single p] at leading_eq
        · simpa [add_comm] using leading_eq
        · intro q _ hqp
          exact hsome_zero q hqp
        · simp
      have hpcoord := coord_eq p
      rw [Fintype.sum_option] at hpcoord
      rw [Finset.sum_eq_single p] at hpcoord
      · have hpair :
            g none * extra.1 (rowOf extra.1 extra.2) +
                g (some p) *
                  baseAtP.1 (rowOf baseAtP.1 baseAtP.2) = 0 := by
          have herow := congrArg Subtype.val hextra_row
          have hbrow := congrArg Subtype.val (colOf_row p)
          have herow' : rowOf extra.1 extra.2 = p.1 := by
            simpa only [rowMap] using herow
          have hbrow' :
              rowOf (colOf p).1 (colOf p).2 = p.1 := by
            simpa only [rowMap] using hbrow
          have hrows :
              rowOf extra.1 extra.2 =
                rowOf (colOf p).1 (colOf p).2 :=
            herow'.trans hbrow'.symm
          have hsecond :
              (colOf p).1 (rowOf extra.1 extra.2) =
                baseAtP.1 (rowOf baseAtP.1 baseAtP.2) := by
            rw [hrows]
          dsimp only [b] at hpcoord
          rw [← herow'] at hpcoord
          rw [hsecond] at hpcoord
          simpa only [baseAtP] using hpcoord
        have hnone : g none = 0 := by
          have hfactor :
              g none *
                (extra.1 (rowOf extra.1 extra.2) -
                  baseAtP.1 (rowOf baseAtP.1 baseAtP.2)) = 0 := by
            calc
              _ = g none * extra.1 (rowOf extra.1 extra.2) +
                    g (some p) *
                      baseAtP.1 (rowOf baseAtP.1 baseAtP.2) := by
                have hgp : g (some p) = -g none :=
                  eq_neg_of_add_eq_zero_right hlead_two
                rw [hgp]
                ring
              _ = 0 := hpair
          exact (mul_eq_zero.mp hfactor).resolve_right
            (sub_ne_zero.mpr hextra_val_ne)
        have hpzero : g (some p) = 0 := by
          rw [hnone, zero_add] at hlead_two
          exact hlead_two
        cases idx with
        | none => exact hnone
        | some q =>
            by_cases hqp : q = p
            · simpa [hqp] using hpzero
            · exact hsome_zero q hqp
      · intro q _ hqp
        rw [hsome_zero q hqp]
        simp
      · simp
    have hrange_subset :
        Set.range b ⊆
          (fun z : Fin C.rowCount → F => ((1 : F), z)) ''
            (C.columns : Set (Fin C.rowCount → F)) := by
      intro z hz
      rcases hz with ⟨idx, rfl⟩
      cases idx with
      | none => exact ⟨extra.1, extra.2, rfl⟩
      | some q => exact ⟨(colOf q).1, (colOf q).2, rfl⟩
    have hfinrank :
        Fintype.card (Option {q // q ∈ SupportRows C}) ≤
          AffineRank C := by
      rw [← finrank_span_eq_card hb]
      unfold AffineRank
      exact Submodule.finrank_mono (Submodule.span_mono hrange_subset)
    simpa using hfinrank
  exact ⟨hsupport_le, hcard_bound, hrank_equal, hrank_extra⟩
