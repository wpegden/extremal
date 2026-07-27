import Tablet.AffineRank

attribute [local instance] Classical.decEq

-- [TABLET NODE: AffineRankPivot]
theorem AffineRankPivot {F : Type} [Field F] {n : Nat}
    (C : Finset (Fin (n + 1) → F)) (p : Fin (n + 1))
    (a b : F) (v : Fin (n + 1) → F)
    (hconst : ∀ x ∈ C, x p = a) (hv : v p = b) (hab : a ≠ b) :
    AffineRank
        { rowCount := n + 1
          columns := insert v C } =
      AffineRank
          { rowCount := n + 1
            columns := C } + 1 := by
-- BODY
  classical
  set A : Submodule F (F × (Fin (n + 1) → F)) :=
    Submodule.span F ((fun x : Fin (n + 1) → F => ((1 : F), x)) '' (C : Set (Fin (n + 1) → F)))
    with hA
  have hv_notin_A : ((1 : F), v) ∉ A := by
    let φ : (F × (Fin (n + 1) → F)) →ₗ[F] F := {
      toFun := λ ⟨t, z⟩ => z p - a * t
      map_add' := by
        intro u v
        rcases u with ⟨tu, zu⟩
        rcases v with ⟨tv, zv⟩
        dsimp
        ring
      map_smul' := by
        intro c u
        rcases u with ⟨tu, zu⟩
        dsimp
        ring
    }
    have hφ_zero_on_gen : ∀ x ∈ C, φ ((1 : F), x) = 0 := by
      intro x hx
      dsimp [φ]
      have hxp := hconst x hx
      simp [hxp]
    have hφ_v : φ ((1 : F), v) ≠ 0 := by
      dsimp [φ]
      rw [hv]
      have : b - a * (1 : F) = b - a := by simp
      rw [this]
      intro h_eq
      apply hab
      exact (sub_eq_zero.mp h_eq).symm
    intro h_mem
    have hφ_zero : φ ((1 : F), v) = 0 :=
      Submodule.span_induction (p := λ w _ => φ w = 0)
        (mem := by
          rintro w ⟨x, hx, rfl⟩
          exact hφ_zero_on_gen x hx)
        (zero := by simp [φ])
        (add := by
          intro x y hx hy hx' hy'
          dsimp [φ] at hx' hy'
          have hx'' := sub_eq_zero.mp hx'
          have hy'' := sub_eq_zero.mp hy'
          dsimp [φ]
          rw [hx'', hy'']
          ring)
        (smul := by
          intro c x hx hx'
          dsimp [φ] at hx'
          have hx'' := sub_eq_zero.mp hx'
          dsimp [φ]
          rw [hx'']
          ring)
        h_mem
    exact hφ_v hφ_zero
  have hspan_eq : Submodule.span F
      ((fun x : Fin (n + 1) → F => ((1 : F), x)) '' ((insert v C : Finset (Fin (n + 1) → F)) : Set (Fin (n + 1) → F))) =
      A ⊔ Submodule.span F {((1 : F), v)} := by
    have h_image_insert : (fun x : Fin (n + 1) → F => ((1 : F), x)) '' ((insert v C : Finset (Fin (n + 1) → F)) : Set (Fin (n + 1) → F)) =
        ({((1 : F), v)} : Set (F × (Fin (n + 1) → F))) ∪
        ((fun x : Fin (n + 1) → F => ((1 : F), x)) '' (C : Set (Fin (n + 1) → F))) := by
      ext ⟨t, z⟩
      constructor
      · rintro ⟨x, hx, hx'⟩
        have hx_mem : x ∈ (insert v C : Finset (Fin (n + 1) → F)) := hx
        simp [Finset.mem_insert] at hx_mem
        rcases hx_mem with (rfl | hx_mem)
        · left
          simpa [hx'] using rfl
        · right
          refine ⟨x, hx_mem, ?_⟩
          simpa [hx'] using rfl
      · rintro (h | h)
        · -- h : (t, z) ∈ {(1, v)}
          have h' : (t, z) = ((1 : F), v) := by simpa using h
          rcases h' with ⟨rfl, rfl⟩
          refine ⟨v, by simp, ?_⟩
          rfl
        · -- h : (t, z) ∈ image ... C
          rcases h with ⟨x, hx, hx'⟩
          refine ⟨x, by simp [hx], ?_⟩
          simpa [hx'] using rfl
    rw [h_image_insert]
    rw [Submodule.span_union]
    dsimp [A]
    rw [sup_comm]
  dsimp [AffineRank]
  rw [hspan_eq]
  have h_fin : Module.Finite F (F × (Fin (n + 1) → F)) := by
    infer_instance
  have h := Submodule.finrank_sup_span_singleton hv_notin_A
  simpa [A] using h