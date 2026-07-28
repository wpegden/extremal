import Tablet.AffineRank
import Tablet.IsProfile
import Tablet.LabelFamily
import Tablet.SupportRows

-- [TABLET NODE: SingletonWeightOneAffineGeometry]
theorem SingletonWeightOneAffineGeometry {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (k : Fin s → Nat) (C : VectorFamily F)
    (hsum : ∑ i, k i = 1)
    (hsingle : ∀ i, (L.labels i).card = 1)
    (hprofile : ∀ x ∈ C.columns, IsProfile L k x) :
    AffineRank C = C.columns.card ∧
      C.columns.card = (SupportRows C).card := by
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
        calc
          (∑ j, if x p ∈ L.labels j then 1 else 0) =
              (if x p ∈ L.labels i then 1 else 0) := by
            apply Finset.sum_eq_single i
            · intro j _ hji
              have hnot : x p ∉ L.labels j := by
                intro hj
                exact Finset.disjoint_left.mp
                  (L.pairwise_disjoint hji) hj hi
              simp [hnot]
            · simp
          _ = 1 := by simp [hi]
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
  have rowOf_injective :
      ∀ x (hx : x ∈ C.columns) y (hy : y ∈ C.columns),
        rowOf x hx = rowOf y hy → x = y := by
    intro x hx y hy hrow
    funext q
    by_cases hq : q = rowOf x hx
    · subst q
      have hxne := row_mem x hx
      rcases (hprofile x hx).2 (rowOf x hx) with hxzero | ⟨i, hxi⟩
      · exact (hxne hxzero).elim
      have hki : 0 < k i := by
        rw [← (hprofile x hx).1 i]
        apply Finset.card_pos.mpr
        exact ⟨rowOf x hx, by simp [hxi]⟩
      have hyfilter :
          (Finset.univ.filter fun p => y p ∈ L.labels i).Nonempty := by
        apply Finset.card_pos.mp
        rw [(hprofile y hy).1 i]
        exact hki
      obtain ⟨q, hqy⟩ := hyfilter
      have hqne : y q ≠ 0 := by
        rw [Finset.mem_filter] at hqy
        intro hzero
        exact L.zero_not_mem i (hzero ▸ hqy.2)
      have hqsupp : q ∈ supp y := by simp [supp, hqne]
      have hqrow : q = rowOf y hy := by
        rw [supp_eq y hy] at hqsupp
        simpa using hqsupp
      have hyi : y (rowOf x hx) ∈ L.labels i := by
        rw [hrow, ← hqrow]
        exact (Finset.mem_filter.mp hqy).2
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hsingle i)
      have hxa : x (rowOf x hx) = a := by
        rw [ha] at hxi
        simpa using hxi
      have hya : y (rowOf x hx) = a := by
        rw [ha] at hyi
        simpa using hyi
      rw [hxa, hya]
    · have hxzero : x q = 0 := by
        by_contra hxne
        have hmem : q ∈ supp x := by simp [supp, hxne]
        rw [supp_eq x hx] at hmem
        exact hq (by simpa using hmem)
      have hyzero : y q = 0 := by
        by_contra hyne
        have hmem : q ∈ supp y := by simp [supp, hyne]
        rw [supp_eq y hy] at hmem
        have : q = rowOf y hy := by simpa using hmem
        exact hq (this.trans hrow.symm)
      rw [hxzero, hyzero]
  let b : {x // x ∈ C.columns} → F × (Fin C.rowCount → F) :=
    fun x => ((1 : F), x.1)
  have hb : LinearIndependent F b := by
    rw [Fintype.linearIndependent_iff]
    intro g hrel x
    have hcoord :=
      congrArg (fun z : F × (Fin C.rowCount → F) => z.2 (rowOf x.1 x.2))
        hrel
    have hcoord' :
        (∑ y, g y * y.1 (rowOf x.1 x.2)) = 0 := by
      simpa only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Prod.snd_zero, Pi.zero_apply, b]
        using hcoord
    rw [Finset.sum_eq_single x] at hcoord'
    · exact (mul_eq_zero.mp hcoord').resolve_right (row_mem x.1 x.2)
    · intro y _ hyx
      have hyzero : y.1 (rowOf x.1 x.2) = 0 := by
        by_contra hyne
        have hmem : rowOf x.1 x.2 ∈ supp y.1 := by
          simp [supp, hyne]
        rw [supp_eq y.1 y.2] at hmem
        have hrows : rowOf x.1 x.2 = rowOf y.1 y.2 := by
          simpa using hmem
        have hxy := rowOf_injective x.1 x.2 y.1 y.2 hrows
        exact hyx (Subtype.ext hxy.symm)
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
  have hrank : AffineRank C = C.columns.card := by
    unfold AffineRank
    rw [← hrange, finrank_span_eq_card hb]
    simp
  have hcard_support : C.columns.card = (SupportRows C).card := by
    apply Finset.card_bij (fun x hx => rowOf x hx)
    · intro x hx
      simp only [SupportRows, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨x, hx, row_mem x hx⟩
    · exact rowOf_injective
    · intro p hp
      simp only [SupportRows, Finset.mem_filter, Finset.mem_univ,
        true_and] at hp
      obtain ⟨x, hx, hxp⟩ := hp
      have hmem : p ∈ supp x := by simp [supp, hxp]
      rw [supp_eq x hx] at hmem
      have hp_eq : p = rowOf x hx := by simpa using hmem
      exact ⟨x, hx, hp_eq.symm⟩
  exact ⟨hrank, hcard_support⟩
