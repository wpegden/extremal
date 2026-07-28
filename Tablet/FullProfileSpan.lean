import Tablet.CoordinateSumZero
import Tablet.FullProfileFamily
import Tablet.IsProfile
import Tablet.IsShiftedProfile
import Tablet.LabelFamily
import Tablet.LinearRank

-- [TABLET NODE: FullProfileSpan]
theorem FullProfileSpan
    {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (n : Nat) (k : Fin s → Nat)
    (htotal : 0 < ∑ i, k i) (hfit : ∑ i, k i < n)
    (hregime : s = 1 ∨ ∀ i, (L.labels i).card = 1) :
    CoordinateSumZero F (FullProfileFamily L n k).rowCount ≤
        Submodule.span F
          ((FullProfileFamily L n k).columns :
            Set (Fin (FullProfileFamily L n k).rowCount → F)) ∧
      (IsShiftedProfile L k →
        Submodule.span F
            ((FullProfileFamily L n k).columns :
              Set (Fin (FullProfileFamily L n k).rowCount → F)) =
              CoordinateSumZero F
                (FullProfileFamily L n k).rowCount ∧
          LinearRank (FullProfileFamily L n k) = n - 1) ∧
      (¬ IsShiftedProfile L k →
        Submodule.span F
            ((FullProfileFamily L n k).columns :
              Set (Fin (FullProfileFamily L n k).rowCount → F)) =
              ⊤ ∧
          LinearRank (FullProfileFamily L n k) = n) := by
-- BODY
  classical
  have hn : 0 < n := by omega
  have hn2 : 2 ≤ n := by omega
  have hactive : ∃ i, 0 < k i := by
    by_contra h
    push Not at h
    have hk : ∀ i, k i = 0 :=
      fun i => Nat.eq_zero_of_le_zero (h i)
    simp [hk] at htotal
  let i₀ : Fin s := Classical.choose hactive
  have hi₀ : 0 < k i₀ := Classical.choose_spec hactive
  let ell : Fin s → F := fun i => (L.nonempty i).choose
  have hell (i : Fin s) : ell i ∈ L.labels i :=
    (L.nonempty i).choose_spec
  have hell0 (i : Fin s) : ell i ≠ 0 := by
    intro hzero
    exact L.zero_not_mem i (hzero ▸ hell i)
  let C : Finset (Fin n → F) :=
    (Fintype.piFinset fun _ : Fin n =>
      insert 0 (Finset.univ.biUnion fun i => L.labels i)).filter
        (fun x => IsProfile L k x)
  let A := Σ i : Fin s, Fin (k i)
  let u₀ : A := ⟨i₀, ⟨0, hi₀⟩⟩
  have pairColumns (p q : Fin n) (hpq : p ≠ q) :
      ∃ x x' : Fin n → F, ∃ a : F,
        a ≠ 0 ∧
          x ∈ C ∧
          x' ∈ C ∧
          x p = ell i₀ ∧
          x q = 0 ∧
          x - x' =
            a • (Pi.single p (1 : F) - Pi.single q (1 : F)) := by
    let U := {j : Fin n // j ≠ q}
    have hcardA : Fintype.card A = ∑ i, k i := by
      simp [A]
    have hcardU : Fintype.card U = n - 1 := by
      simp [U]
    have hcardle : Fintype.card A ≤ Fintype.card U := by
      rw [hcardA, hcardU]
      omega
    let g : A ↪ U :=
      (Function.Embedding.nonempty_of_card_le hcardle).some
    let pU : U := ⟨p, hpq⟩
    let tau : U ≃ U := Equiv.swap (g u₀) pU
    let pos : A → Fin n := fun u => (tau (g u)).1
    have hpos_inj : Function.Injective pos := by
      intro u v huv
      apply g.injective
      apply tau.injective
      exact Subtype.ext huv
    have hpos_u₀ : pos u₀ = p := by
      simp [pos, tau, pU]
    have hpos_ne_q (u : A) : pos u ≠ q :=
      (tau (g u)).2
    let x : Fin n → F := fun j =>
      if hj : ∃ u : A, pos u = j
      then ell (Classical.choose hj).1
      else 0
    have hx_pos (u : A) : x (pos u) = ell u.1 := by
      dsimp [x]
      rw [dif_pos (show ∃ v : A, pos v = pos u from ⟨u, rfl⟩)]
      have hu :
          Classical.choose
              (show ∃ v : A, pos v = pos u from ⟨u, rfl⟩) = u :=
        hpos_inj (Classical.choose_spec
          (show ∃ v : A, pos v = pos u from ⟨u, rfl⟩))
      rw [hu]
    have hx_zero {j : Fin n} (hj : ¬ ∃ u : A, pos u = j) :
        x j = 0 := by
      simp [x, hj]
    have hx_mem_iff (j : Fin n) (i : Fin s) :
        x j ∈ L.labels i ↔ ∃ t : Fin (k i), pos ⟨i, t⟩ = j := by
      constructor
      · intro hxj
        by_cases hj : ∃ u : A, pos u = j
        · let u : A := Classical.choose hj
          have hposu : pos u = j := Classical.choose_spec hj
          have hxu : x j = ell u.1 := by
            rw [← hposu, hx_pos]
          have hui : u.1 = i := by
            by_contra hne
            have hd := L.pairwise_disjoint hne
            exact (Finset.disjoint_left.mp hd (hell u.1)
              (hxu ▸ hxj)).elim
          obtain ⟨uIndex, uSlot⟩ := u
          simp only at hui
          subst uIndex
          exact ⟨uSlot, hposu⟩
        · rw [hx_zero hj] at hxj
          exact (L.zero_not_mem i hxj).elim
      · rintro ⟨t, ht⟩
        rw [← ht, hx_pos]
        exact hell i
    have hx_profile : IsProfile L k x := by
      constructor
      · intro i
        symm
        simpa using
          (Finset.card_bij
            (fun t (_ : t ∈ (Finset.univ : Finset (Fin (k i)))) =>
              pos ⟨i, t⟩)
            (by
              intro t ht
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact (hx_mem_iff _ _).2 ⟨t, rfl⟩)
            (by
              intro t₁ ht₁ t₂ ht₂ heq
              exact eq_of_heq
                (Sigma.mk.inj_iff.mp (hpos_inj heq) |>.2))
            (by
              intro j hj
              have hxj : x j ∈ L.labels i :=
                (Finset.mem_filter.mp hj).2
              rcases (hx_mem_iff j i).1 hxj with ⟨t, ht⟩
              exact ⟨t, Finset.mem_univ t, ht⟩))
      · intro j
        by_cases hj : ∃ u : A, pos u = j
        · let u : A := Classical.choose hj
          have hposu : pos u = j := Classical.choose_spec hj
          exact Or.inr ⟨u.1, by
            rw [← hposu, hx_pos]
            exact hell u.1⟩
        · exact Or.inl (hx_zero hj)
    have hx_mem : x ∈ C := by
      dsimp [C]
      rw [Finset.mem_filter]
      refine ⟨?_, hx_profile⟩
      simp only [Fintype.mem_piFinset]
      intro j
      rcases hx_profile.2 j with hz | ⟨i, hi⟩
      · simp [hz]
      · simp
        exact Or.inr ⟨i, hi⟩
    let x' : Fin n → F := fun j => x (Equiv.swap p q j)
    have hx'_profile : IsProfile L k x' := by
      constructor
      · intro i
        rw [← hx_profile.1 i]
        apply Finset.card_bij
          (fun j (_ : j ∈ Finset.univ.filter
              fun j => x' j ∈ L.labels i) => Equiv.swap p q j)
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          simpa [x'] using hj
        · intro j₁ hj₁ j₂ hj₂ heq
          exact (Equiv.swap p q).injective heq
        · intro j hj
          refine ⟨Equiv.swap p q j, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            simpa [x'] using hj
          · simp
      · intro j
        exact hx_profile.2 (Equiv.swap p q j)
    have hx'_mem : x' ∈ C := by
      dsimp [C]
      rw [Finset.mem_filter]
      refine ⟨?_, hx'_profile⟩
      simp only [Fintype.mem_piFinset]
      intro j
      rcases hx'_profile.2 j with hz | ⟨i, hi⟩
      · simp [hz]
      · simp
        exact Or.inr ⟨i, hi⟩
    have hxp : x p = ell i₀ := by
      rw [← hpos_u₀, hx_pos]
    have hxq : x q = 0 := by
      apply hx_zero
      intro h
      rcases h with ⟨u, hu⟩
      exact hpos_ne_q u hu
    refine ⟨x, x', ell i₀, hell0 i₀, hx_mem, hx'_mem, hxp, hxq, ?_⟩
    ext j
    by_cases hjp : j = p
    · subst j
      simp [x', hxp, hxq, hpq]
    · by_cases hjq : j = q
      · subst j
        simp [x', hxp, hxq, hpq, hpq.symm]
      · simp [x', Equiv.swap_apply_of_ne_of_ne hjp hjq,
          Pi.single_apply, hjp, hjq]
  let W : Submodule F (Fin n → F) :=
    Submodule.span F (C : Set (Fin n → F))
  have hdiff (p q : Fin n) (hpq : p ≠ q) :
      Pi.single p (1 : F) - Pi.single q (1 : F) ∈ W := by
    rcases pairColumns p q hpq with
      ⟨x, x', a, ha, hx, hx', hxp, hxq, hxx'⟩
    have hxW : x ∈ W := Submodule.subset_span hx
    have hx'W : x' ∈ W := Submodule.subset_span hx'
    have hscaled :
        a • (Pi.single p (1 : F) - Pi.single q (1 : F)) ∈ W := by
      rw [← hxx']
      exact W.sub_mem hxW hx'W
    have hinv := W.smul_mem a⁻¹ hscaled
    simpa [smul_smul, ha] using hinv
  have hHleW : CoordinateSumZero F n ≤ W := by
    intro y hy
    have hysum : ∑ j, y j = 0 := by
      change
        (Fintype.linearCombination F
          (fun _ : Fin n => (1 : F))) y = 0 at hy
      simpa [Fintype.linearCombination_apply] using hy
    let q₀ : Fin n := ⟨0, hn⟩
    have hydecomp :
        y = ∑ p ∈ Finset.univ.erase q₀,
          y p • (Pi.single p (1 : F) - Pi.single q₀ (1 : F)) := by
      ext j
      by_cases hj : j = q₀
      · subst j
        have hsplit :=
          Finset.sum_erase_add (Finset.univ : Finset (Fin n)) y
            (Finset.mem_univ q₀)
        rw [hysum] at hsplit
        calc
          y q₀ = -(∑ p ∈ Finset.univ.erase q₀, y p) :=
            eq_neg_of_add_eq_zero_right hsplit
          _ = ∑ p ∈ Finset.univ.erase q₀, -y p := by
            rw [Finset.sum_neg_distrib]
          _ = ∑ p ∈ Finset.univ.erase q₀,
              y p •
                ((Pi.single p (1 : F) - Pi.single q₀ (1 : F)) :
                  Fin n → F) q₀ := by
            apply Finset.sum_congr rfl
            intro p hp
            have hpne : p ≠ q₀ := Finset.ne_of_mem_erase hp
            simp [Pi.single_apply, hpne]
          _ = ((∑ p ∈ Finset.univ.erase q₀,
              y p •
                ((Pi.single p (1 : F) - Pi.single q₀ (1 : F)) :
                  Fin n → F)) : Fin n → F) q₀ := by
            simp
      · calc
          y j = ∑ p ∈ Finset.univ.erase q₀,
              if j = p then y p else 0 := by
            have hjmem : j ∈ Finset.univ.erase q₀ := by simp [hj]
            simp [Finset.sum_ite_eq, hjmem]
          _ = ∑ p ∈ Finset.univ.erase q₀,
              y p •
                ((Pi.single p (1 : F) - Pi.single q₀ (1 : F)) :
                  Fin n → F) j := by
            apply Finset.sum_congr rfl
            intro p hp
            by_cases hpj : j = p
            · subst p
              simp [Pi.single_apply, hj]
            · simp [Pi.single_apply, hpj, hj]
          _ = ((∑ p ∈ Finset.univ.erase q₀,
              y p •
                ((Pi.single p (1 : F) - Pi.single q₀ (1 : F)) :
                  Fin n → F)) : Fin n → F) j := by
            simp
    rw [hydecomp]
    apply W.sum_mem
    intro p hp
    apply W.smul_mem
    exact hdiff p q₀ (Finset.ne_of_mem_erase hp)
  let sigma : (Fin n → F) →ₗ[F] F :=
    Fintype.linearCombination F (fun _ : Fin n => (1 : F))
  have hsigma_apply (x : Fin n → F) :
      sigma x = ∑ j, x j := by
    simp [sigma, Fintype.linearCombination_apply]
  have hsigma_ne : sigma ≠ 0 := by
    intro hsigma
    let q₀ : Fin n := ⟨0, hn⟩
    let e : Fin n → F := Pi.single q₀ 1
    have he0 : sigma e = 0 := by
      rw [hsigma, LinearMap.zero_apply]
    have he1 : sigma e = 1 := by
      rw [hsigma_apply]
      simp [e]
    exact one_ne_zero (he1 ▸ he0)
  have hfinrankH :
      Module.finrank F (CoordinateSumZero F n) = n - 1 := by
    have hrange : Module.finrank F (LinearMap.range sigma) = 1 := by
      have hle : Module.finrank F (LinearMap.range sigma) ≤ 1 := by
        simpa using (LinearMap.range sigma).finrank_le
      have hpos : 0 < Module.finrank F (LinearMap.range sigma) := by
        by_contra h
        have hzero : Module.finrank F (LinearMap.range sigma) = 0 := by
          omega
        have hrange_bot : LinearMap.range sigma = ⊥ :=
          Submodule.finrank_eq_zero.mp hzero
        apply hsigma_ne
        apply LinearMap.ext
        intro x
        have hxrange : sigma x ∈ LinearMap.range sigma :=
          LinearMap.mem_range.mpr ⟨x, rfl⟩
        rw [hrange_bot] at hxrange
        simpa using hxrange
      omega
    have htotalrank : Module.finrank F (Fin n → F) = n := by
      simp
    have hranknull := LinearMap.finrank_range_add_finrank_ker sigma
    have hker : Module.finrank F (LinearMap.ker sigma) = n - 1 := by
      rw [hrange, htotalrank] at hranknull
      omega
    simpa [CoordinateSumZero, sigma] using hker
  have profileSumSingleton
      (z : Fin s → F) (hzlabels : ∀ i, L.labels i = {z i})
      (x : Fin n → F) (hx : IsProfile L k x) :
      ∑ j, x j = ∑ i, (k i : F) * z i := by
    have hpoint (j : Fin n) :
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
          · intro q hq hqi
            simp only [ite_eq_right_iff]
            intro hqmem
            exact (Finset.disjoint_left.mp
              (L.pairwise_disjoint hqi) hqmem hi).elim
          · simp
        simpa [hi] using hsumeq
    calc
      ∑ j, x j =
          ∑ j, ∑ i : Fin s,
            if x j ∈ L.labels i then x j else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hpoint j
      _ = ∑ i : Fin s, ∑ j,
            if x j ∈ L.labels i then x j else 0 := by
        rw [Finset.sum_comm]
      _ = ∑ i : Fin s, (k i : F) * z i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [← Finset.sum_filter]
        calc
          ∑ j ∈ Finset.univ.filter
              (fun j => x j ∈ L.labels i), x j =
              ∑ _j ∈ Finset.univ.filter
                (fun j => x j ∈ L.labels i), z i := by
            apply Finset.sum_congr rfl
            intro j hj
            have hm : x j ∈ L.labels i :=
              (Finset.mem_filter.mp hj).2
            rw [hzlabels i] at hm
            simpa using hm
          _ = ((Finset.univ.filter
                (fun j => x j ∈ L.labels i)).card : F) * z i := by
            simp
          _ = (k i : F) * z i := by rw [hx.1 i]
  have topOfExtra (v : Fin n → F) (hvW : v ∈ W)
      (hvsigma : sigma v ≠ 0) : W = ⊤ := by
    apply top_unique
    intro y hy
    let c : F := sigma y / sigma v
    have hker : y - c • v ∈ CoordinateSumZero F n := by
      change
        (Fintype.linearCombination F
          (fun _ : Fin n => (1 : F))) (y - c • v) = 0
      change sigma (y - c • v) = 0
      rw [map_sub, map_smul]
      dsimp [c]
      field_simp
      ring
    have hbase : y - c • v ∈ W := hHleW hker
    have hscaled : c • v ∈ W := W.smul_mem c hvW
    convert W.add_mem hbase hscaled using 1 <;> module
  refine ⟨?_, ?_⟩
  · change CoordinateSumZero F n ≤ W
    exact hHleW
  · constructor
    · intro hshifted
      rcases hshifted with ⟨z, hzlabels, hzsum⟩
      have hWleH : W ≤ CoordinateSumZero F n := by
        rw [Submodule.span_le]
        intro x hx
        have hxprofile : IsProfile L k x := by
          dsimp [C] at hx
          exact (Finset.mem_filter.mp hx).2
        have hxsum := profileSumSingleton z hzlabels x hxprofile
        change
          (Fintype.linearCombination F
            (fun _ : Fin n => (1 : F))) x = 0
        rw [Fintype.linearCombination_apply]
        simpa [hxsum] using hzsum
      have hWeq : W = CoordinateSumZero F n :=
        le_antisymm hWleH hHleW
      constructor
      · change W = CoordinateSumZero F n
        exact hWeq
      · change Module.finrank F W = n - 1
        rw [hWeq]
        exact hfinrankH
    · intro hnotshifted
      by_cases hsingle : ∀ i, (L.labels i).card = 1
      · have hzlabels : ∀ i, L.labels i = {ell i} := by
          intro i
          apply Finset.eq_singleton_iff_unique_mem.mpr
          refine ⟨hell i, ?_⟩
          intro a ha
          have hle : (L.labels i).card ≤ 1 := by
            rw [hsingle i]
          exact Finset.card_le_one.mp hle a ha (ell i) (hell i)
        have hzsum : (∑ i, (k i : F) * ell i) ≠ 0 := by
          intro hz
          exact hnotshifted ⟨ell, hzlabels, hz⟩
        let p : Fin n := ⟨0, hn⟩
        let q : Fin n := ⟨1, hn2⟩
        have hpq : p ≠ q := by simp [p, q]
        rcases pairColumns p q hpq with
          ⟨x, x', a, ha, hx, hx', hxp, hxq, hxx'⟩
        have hxprofile : IsProfile L k x := by
          dsimp [C] at hx
          exact (Finset.mem_filter.mp hx).2
        have hxsigma : sigma x ≠ 0 := by
          rw [hsigma_apply, profileSumSingleton ell hzlabels x hxprofile]
          exact hzsum
        have hxW : x ∈ W := Submodule.subset_span hx
        have htop := topOfExtra x hxW hxsigma
        constructor
        · change W = ⊤
          exact htop
        · change Module.finrank F W = n
          rw [htop]
          simp
      · have hsone : s = 1 := hregime.resolve_right hsingle
        subst s
        have hcardne : (L.labels 0).card ≠ 1 := by
          intro hcard
          apply hsingle
          intro i
          simpa [Fin.eq_zero i] using hcard
        have hcardpos : 0 < (L.labels 0).card :=
          Finset.card_pos.mpr (L.nonempty 0)
        have hcardtwo : 1 < (L.labels 0).card := by omega
        have hbexists : ∃ b ∈ L.labels 0, b ≠ ell 0 := by
          by_contra h
          push Not at h
          have heq : L.labels 0 = {ell 0} := by
            apply Finset.eq_singleton_iff_unique_mem.mpr
            exact ⟨hell 0, fun b hb => h b hb⟩
          rw [heq] at hcardtwo
          simp at hcardtwo
        rcases hbexists with ⟨b, hb, hbne⟩
        let p : Fin n := ⟨0, hn⟩
        let q : Fin n := ⟨1, hn2⟩
        have hpq : p ≠ q := by simp [p, q]
        rcases pairColumns p q hpq with
          ⟨x, x', a, ha, hx, hx', hxp, hxq, hxx'⟩
        have hi₀zero : i₀ = 0 := Fin.eq_zero i₀
        have hxp0 : x p = ell 0 := by
          simpa [hi₀zero] using hxp
        have hxprofile : IsProfile L k x := by
          dsimp [C] at hx
          exact (Finset.mem_filter.mp hx).2
        let xB : Fin n → F := fun j => if j = p then b else x j
        have hxB_mem_iff (j : Fin n) :
            xB j ∈ L.labels 0 ↔ x j ∈ L.labels 0 := by
          by_cases hj : j = p
          · subst j
            simp [xB, hxp0, hb, hell]
          · simp [xB, hj]
        have hxBprofile : IsProfile L k xB := by
          constructor
          · intro i
            have hi : i = 0 := Fin.eq_zero i
            subst i
            simpa only [hxB_mem_iff] using hxprofile.1 0
          · intro j
            by_cases hj : j = p
            · subst j
              exact Or.inr ⟨0, by simpa [xB] using hb⟩
            · simpa [xB, hj] using hxprofile.2 j
        have hxB : xB ∈ C := by
          dsimp [C]
          rw [Finset.mem_filter]
          refine ⟨?_, hxBprofile⟩
          simp only [Fintype.mem_piFinset]
          intro j
          rcases hxBprofile.2 j with hz | ⟨i, hi⟩
          · exact Finset.mem_insert.mpr (Or.inl hz)
          · exact Finset.mem_insert.mpr
              (Or.inr (Finset.mem_biUnion.mpr
                ⟨i, Finset.mem_univ i, hi⟩))
        have hcoef : ell 0 - b ≠ 0 := sub_ne_zero.mpr hbne.symm
        have hdiffB :
            x - xB =
              (ell 0 - b) • (Pi.single p (1 : F) : Fin n → F) := by
          ext j
          by_cases hj : j = p
          · subst j
            simp [xB, hxp0]
          · simp [xB, Pi.single_apply, hj]
        have hxW : x ∈ W := Submodule.subset_span hx
        have hxBW : xB ∈ W := Submodule.subset_span hxB
        have hscaled :
            (ell 0 - b) • (Pi.single p (1 : F) : Fin n → F) ∈ W := by
          rw [← hdiffB]
          exact W.sub_mem hxW hxBW
        have heW := W.smul_mem (ell 0 - b)⁻¹ hscaled
        have he : Pi.single p (1 : F) ∈ W := by
          simpa [smul_smul, hcoef] using heW
        have hesigma : sigma (Pi.single p (1 : F)) ≠ 0 := by
          rw [hsigma_apply]
          simp
        have htop := topOfExtra (Pi.single p (1 : F)) he hesigma
        constructor
        · change W = ⊤
          exact htop
        · change Module.finrank F W = n
          rw [htop]
          simp
