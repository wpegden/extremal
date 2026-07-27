import Tablet.AffineRank
import Tablet.ExactProfileCount
import Tablet.FullProfileFamily
import Tablet.IsProfile
import Tablet.LabelFamily
import Tablet.LabelProduct
import Tablet.ProfileMultinomial
import Tablet.SupportRows
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

-- [TABLET NODE: FullProfileConstruction]
theorem FullProfileConstruction {F : Type} [Field F]
    {s : Nat} (L : LabelFamily F s) (n : Nat) (k : Fin s → Nat) :
    (FullProfileFamily L n k).columns.card =
        ProfileMultinomial n k * LabelProduct L k ∧
      ((0 < n ∧ ∀ i, (L.labels i).card = 1) →
        AffineRank (FullProfileFamily L n k) ≤ n) ∧
      ((s = 1 ∧ ∃ i, 1 < (L.labels i).card) →
        AffineRank (FullProfileFamily L n k) ≤ n + 1) ∧
      ((0 < ∑ i, k i ∧ ∑ i, k i ≤ n) →
        (SupportRows (FullProfileFamily L n k)).card = n) := by
-- BODY
  classical
  have hmem (x : Fin n → F) :
      x ∈ (FullProfileFamily L n k).columns ↔ IsProfile L k x := by
    change x ∈
      (Fintype.piFinset fun _ : Fin n =>
        insert 0 (Finset.univ.biUnion fun i => L.labels i)).filter
          (fun x => IsProfile L k x) ↔ IsProfile L k x
    constructor
    · intro hx
      exact (Finset.mem_filter.mp hx).2
    · intro hx
      rw [Finset.mem_filter]
      refine ⟨?_, hx⟩
      simp only [Fintype.mem_piFinset]
      intro j
      rcases hx.2 j with hx0 | ⟨i, hi⟩
      · simp [hx0]
      · simp
        exact Or.inr ⟨i, hi⟩
  have hcard :
      (FullProfileFamily L n k).columns.card =
        ProfileMultinomial n k * LabelProduct L k := by
    rw [← ExactProfileCount L n k]
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    exact hmem x
  refine ⟨hcard, ?_, ?_, ?_⟩
  · rintro ⟨hn, hsingle⟩
    let ell : Fin s → F := fun i => (L.nonempty i).choose
    have hell (i : Fin s) : ell i ∈ L.labels i :=
      (L.nonempty i).choose_spec
    have hlabels (i : Fin s) : L.labels i = {ell i} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hell i, ?_⟩
      intro a ha
      have hle : (L.labels i).card ≤ 1 := by
        rw [hsingle i]
      exact Finset.card_le_one.mp hle a ha (ell i) (hell i)
    let c : F := ∑ i, (k i : F) * ell i
    have hsum {m : Nat} (x : Fin m → F) (hx : IsProfile L k x) :
        ∑ j, x j = c := by
      have hpoint (j : Fin m) :
          x j =
            ∑ i : Fin s, if x j ∈ L.labels i then x j else 0 := by
        rcases hx.2 j with hx0 | ⟨i, hi⟩
        · simp [hx0, L.zero_not_mem]
        · symm
          have hsumeq :
              (∑ q : Fin s,
                if x j ∈ L.labels q then x j else 0) =
                  (if x j ∈ L.labels i then x j else 0) := by
            apply Finset.sum_eq_single i
            · intro q _ hqi
              simp only [ite_eq_right_iff]
              intro hq
              exact (Finset.disjoint_left.mp
                (L.pairwise_disjoint hqi) hq hi).elim
            · simp
          simpa [hi] using hsumeq
      calc
        ∑ j, x j =
            ∑ j, ∑ i : Fin s,
              if x j ∈ L.labels i then x j else 0 := by
          apply Finset.sum_congr rfl
          intro j _
          exact hpoint j
        _ = ∑ i : Fin s, ∑ j,
              if x j ∈ L.labels i then x j else 0 := by
          rw [Finset.sum_comm]
        _ = ∑ i : Fin s, (k i : F) * ell i := by
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_filter]
          calc
            ∑ j ∈ Finset.univ.filter
                (fun j => x j ∈ L.labels i), x j =
                ∑ _j ∈ Finset.univ.filter
                  (fun j => x j ∈ L.labels i), ell i := by
              apply Finset.sum_congr rfl
              intro j hj
              have hm : x j ∈ L.labels i :=
                (Finset.mem_filter.mp hj).2
              rw [hlabels i] at hm
              simpa using hm
            _ = ((Finset.univ.filter
                  (fun j => x j ∈ L.labels i)).card : F) * ell i := by
              simp
            _ = (k i : F) * ell i := by rw [hx.1 i]
        _ = c := rfl
    let N := (FullProfileFamily L n k).rowCount
    let Phi : (F × (Fin N → F)) →ₗ[F] F :=
      { toFun := fun z => ∑ j, z.2 j - c * z.1
        map_add' := by
          intro z w
          simp [Finset.sum_add_distrib]
          ring
        map_smul' := by
          intro a z
          simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
            smul_eq_mul, RingHom.id_apply]
          rw [← Finset.mul_sum]
          ring }
    let A : Submodule F (F × (Fin N → F)) :=
      Submodule.span F
        ((fun x : Fin N → F => ((1 : F), x)) ''
          ((FullProfileFamily L n k).columns :
            Set (Fin (FullProfileFamily L n k).rowCount → F)))
    have hspan : A ≤ LinearMap.ker Phi := by
      rw [Submodule.span_le]
      rintro z ⟨x, hx, rfl⟩
      change Phi ((1 : F), x) = 0
      dsimp [Phi]
      rw [hsum x (hmem x |>.mp hx)]
      ring
    have hN : N = n := by rfl
    let j0 : Fin N := ⟨0, by simpa [hN] using hn⟩
    have hsurj : Function.Surjective Phi := by
      intro y
      refine ⟨(0, fun j => if j = j0 then y else 0), ?_⟩
      dsimp [Phi]
      simp
    have hrange : LinearMap.range Phi = ⊤ :=
      LinearMap.range_eq_top.mpr hsurj
    have hambient :
        Module.finrank F (F × (Fin N → F)) = n + 1 := by
      rw [Module.finrank_prod, Module.finrank_pi_fintype]
      simp only [Module.finrank_self, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [Fintype.card_fin, hN]
      exact Nat.add_comm 1 n
    have hranknull := LinearMap.finrank_range_add_finrank_ker Phi
    have hrangefin : Module.finrank F (LinearMap.range Phi) = 1 := by
      rw [hrange]
      simp
    rw [hrangefin, hambient] at hranknull
    have hker : Module.finrank F (LinearMap.ker Phi) = n := by
      omega
    change Module.finrank F A ≤ n
    calc
      Module.finrank F A ≤ Module.finrank F (LinearMap.ker Phi) :=
        Submodule.finrank_mono hspan
      _ = n := hker
  · intro _
    unfold AffineRank
    calc
      Module.finrank F
          (Submodule.span F
            ((fun x : Fin (FullProfileFamily L n k).rowCount → F =>
              ((1 : F), x)) ''
              ((FullProfileFamily L n k).columns :
                Set (Fin (FullProfileFamily L n k).rowCount → F)))) ≤
          Module.finrank F
            (F × (Fin (FullProfileFamily L n k).rowCount → F)) :=
        Submodule.finrank_le _
      _ = n + 1 := by
        rw [Module.finrank_prod, Module.finrank_pi_fintype]
        simp only [Module.finrank_self, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mul_one]
        have hrow : (FullProfileFamily L n k).rowCount = n := by
          rfl
        have hfin :
            Fintype.card
              (Fin (FullProfileFamily L n k).rowCount) = n := by
          rw [hrow]
          exact Fintype.card_fin n
        rw [hfin]
        exact Nat.add_comm 1 n
  · rintro ⟨hksum_pos, hksum_le⟩
    have hlabelProduct_pos : 0 < LabelProduct L k := by
      unfold LabelProduct
      apply Finset.prod_pos
      intro i _
      exact pow_pos (Finset.card_pos.mpr (L.nonempty i)) _
    have hmultinomial_pos : 0 < ProfileMultinomial n k := by
      simp only [ProfileMultinomial, if_pos hksum_le]
      exact Nat.multinomial_pos _ _
    have hprofiles_pos :
        0 < Set.ncard {x : Fin n → F | IsProfile L k x} := by
      rw [ExactProfileCount L n k]
      exact Nat.mul_pos hmultinomial_pos hlabelProduct_pos
    have hprofiles_finite :
        {x : Fin n → F | IsProfile L k x}.Finite :=
      Set.finite_of_ncard_pos hprofiles_pos
    obtain ⟨x, hxprofile⟩ :=
      (Set.ncard_pos hprofiles_finite).mp hprofiles_pos
    have hxnonzero : ∃ j, x j ≠ 0 := by
      by_contra h
      have hzero : ∀ j, x j = 0 := by
        intro j
        exact not_ne_iff.mp (not_exists.mp h j)
      have hkzero (i : Fin s) : k i = 0 := by
        rw [← hxprofile.1 i]
        simp [hzero, L.zero_not_mem]
      have : ∑ i, k i = 0 := by
        simp [hkzero]
      omega
    obtain ⟨j0, hj0⟩ := hxnonzero
    unfold SupportRows
    change
      (Finset.univ.filter fun j : Fin n =>
        ∃ y ∈ (FullProfileFamily L n k).columns, y j ≠ 0).card = n
    have hsupport :
        (Finset.univ.filter fun j : Fin n =>
          ∃ y ∈ (FullProfileFamily L n k).columns, y j ≠ 0) =
            Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro j
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      let e : Fin n ≃ Fin n := Equiv.swap j j0
      let y : Fin n → F := fun q => x (e q)
      have hyprofile : IsProfile L k y := by
        unfold IsProfile at hxprofile ⊢
        constructor
        · intro i
          rw [← hxprofile.1 i]
          apply Finset.card_bij
              (fun q _ => e q)
          · intro q hq
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
              y] using hq
          · intro q₁ _ q₂ _ heq
            exact e.injective heq
          · intro q hq
            refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
              y, e.apply_symm_apply] using hq
        · intro q
          exact hxprofile.2 (e q)
      refine ⟨y, (hmem y).mpr hyprofile, ?_⟩
      simpa [y, e] using hj0
    rw [hsupport, Finset.card_univ, Fintype.card_fin]
