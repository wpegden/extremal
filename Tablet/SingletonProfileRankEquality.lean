import Tablet.AffineRank
import Tablet.AffineRankSandwich
import Tablet.IsProfile
import Tablet.LabelFamily
import Tablet.LinearRank

-- [TABLET NODE: SingletonProfileRankEquality]
theorem SingletonProfileRankEquality {F : Type} [Field F] {s : Nat}
    (L : LabelFamily F s) (k : Fin s → Nat) (ell : Fin s → F)
    (C : VectorFamily F)
    (hlabels : ∀ i, L.labels i = {ell i})
    (hweight : ∑ i, (k i : F) * ell i ≠ 0)
    (hprofile : ∀ x ∈ C.columns, IsProfile L k x) :
    AffineRank C = LinearRank C := by
-- BODY
  classical
  let c : F := ∑ i, (k i : F) * ell i
  have hc : c ≠ 0 := by
    simpa [c] using hweight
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
          _ = (k i : F) * ell i := by
            rw [hx.1 i]
      _ = c := rfl
  let U : Submodule F (Fin C.rowCount → F) :=
    Submodule.span F (C.columns : Set (Fin C.rowCount → F))
  let A : Submodule F (F × (Fin C.rowCount → F)) :=
    Submodule.span F
      ((fun x : Fin C.rowCount → F => ((1 : F), x)) ''
        (C.columns : Set (Fin C.rowCount → F)))
  let T : (Fin C.rowCount → F) →ₗ[F]
      (F × (Fin C.rowCount → F)) :=
    { toFun := fun y => (c⁻¹ * ∑ j, y j, y)
      map_add' := by
        intro y z
        ext <;> simp [Finset.sum_add_distrib, mul_add]
      map_smul' := by
        intro a y
        ext
        · simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            Prod.smul_fst]
          rw [← Finset.mul_sum]
          ring
        · rfl }
  have hT (x : Fin C.rowCount → F) (hx : IsProfile L k x) :
      T x = ((1 : F), x) := by
    apply Prod.ext
    · simp [T, hsum x hx, hc]
    · rfl
  have hgenerators :
      T '' (C.columns : Set (Fin C.rowCount → F)) =
        (fun x : Fin C.rowCount → F => ((1 : F), x)) ''
          (C.columns : Set (Fin C.rowCount → F)) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (hT x (hprofile x hx)).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, hT x (hprofile x hx)⟩
  have hmap : U.map T = A := by
    dsimp [U, A]
    rw [Submodule.map_span, hgenerators]
  let projection : (F × (Fin C.rowCount → F)) →ₗ[F]
      (Fin C.rowCount → F) :=
    LinearMap.snd F F (Fin C.rowCount → F)
  have hback : (U.map T).map projection = U := by
    ext y
    constructor
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      simpa [projection, T] using hx
    · intro hy
      exact ⟨T y, ⟨y, hy, rfl⟩, by simp [projection, T]⟩
  have hfinrank :
      Module.finrank F (U.map T) = Module.finrank F U := by
    apply le_antisymm
    · exact Submodule.finrank_map_le T U
    · calc
        Module.finrank F U =
            Module.finrank F ((U.map T).map projection) := by
          rw [hback]
        _ ≤ Module.finrank F (U.map T) :=
          Submodule.finrank_map_le projection (U.map T)
  change Module.finrank F A = Module.finrank F U
  rw [← hmap]
  exact hfinrank
