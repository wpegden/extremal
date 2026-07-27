import Tablet.AffineRank
import Tablet.CoordinateSlice
import Tablet.DeleteCoordinate

-- [TABLET NODE: FixedCoordinateSliceDeletion]
theorem FixedCoordinateSliceDeletion {F : Type} [Field F] {n : Nat}
    (C : Finset (Fin (n + 1) → F)) (p : Fin (n + 1)) (a : F) :
    (DeleteCoordinate (CoordinateSlice C p a) p).columns.card =
        (CoordinateSlice C p a).card ∧
      AffineRank (DeleteCoordinate (CoordinateSlice C p a) p) =
        AffineRank
          { rowCount := n + 1
            columns := CoordinateSlice C p a } := by
-- BODY
classical
  have hcard : (DeleteCoordinate (CoordinateSlice C p a) p).columns.card = (CoordinateSlice C p a).card := by
    dsimp [DeleteCoordinate, CoordinateSlice]
    apply Finset.card_image_of_injOn
    intro x hx y hy h
    have hxp : x p = a := (Finset.mem_filter.mp hx).2
    have hyp : y p = a := (Finset.mem_filter.mp hy).2
    have hx_eq : x = Fin.insertNth p (x p) (p.removeNth x) := by
      symm; exact Fin.insertNth_self_removeNth p x
    have hy_eq : y = Fin.insertNth p (y p) (p.removeNth y) := by
      symm; exact Fin.insertNth_self_removeNth p y
    have h_remove : p.removeNth x = p.removeNth y := by
      simpa using h
    calc
      x = Fin.insertNth p (x p) (p.removeNth x) := hx_eq
      _ = Fin.insertNth p a (p.removeNth x) := by rw [hxp]
      _ = Fin.insertNth p a (p.removeNth y) := by rw [h_remove]
      _ = Fin.insertNth p (y p) (p.removeNth y) := by rw [hyp]
      _ = y := hy_eq.symm
  have hrank : AffineRank (DeleteCoordinate (CoordinateSlice C p a) p) =
      AffineRank { rowCount := n + 1, columns := CoordinateSlice C p a } := by
    dsimp [AffineRank, DeleteCoordinate, CoordinateSlice]
    let S1 := Submodule.span F
      ((fun (x : Fin n → F) => ((1 : F), x)) ''
        ((C.filter fun x => x p = a).image (fun x => p.removeNth x) : Set (Fin n → F)))
    let S2 := Submodule.span F
      ((fun (x : Fin (n + 1) → F) => ((1 : F), x)) ''
        ((C.filter fun x => x p = a) : Set (Fin (n + 1) → F)))
    let φ : (F × (Fin n → F)) →ₗ[F] (F × (Fin (n + 1) → F)) :=
      { toFun := λ ⟨t, y⟩ => (t, Fin.insertNth p (a * t) y)
        map_add' := by
          intro u v
          rcases u with ⟨tu, yu⟩
          rcases v with ⟨tv, yv⟩
          apply Prod.ext
          · simp [Pi.add_apply, mul_add]
          · ext i
            by_cases hi : i = p
            · subst hi; simp [Fin.insertNth_apply_same, Pi.add_apply, mul_add]
            · have ⟨j, hj⟩ := Fin.exists_succAbove_eq hi
              subst hj; simp [Fin.insertNth_apply_succAbove, Pi.add_apply]
        map_smul' := by
          intro c u
          rcases u with ⟨tc, yc⟩
          apply Prod.ext
          · simp [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
          · ext i
            by_cases hi : i = p
            · subst hi; simp [Fin.insertNth_apply_same, Pi.smul_apply, smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
            · have ⟨j, hj⟩ := Fin.exists_succAbove_eq hi
              subst hj; simp [Fin.insertNth_apply_succAbove, Pi.smul_apply, smul_eq_mul] }
    let ψ : (F × (Fin (n + 1) → F)) →ₗ[F] (F × (Fin n → F)) :=
      { toFun := λ ⟨t, x⟩ => (t, p.removeNth x)
        map_add' := by
          intro u v
          rcases u with ⟨tu, xu⟩
          rcases v with ⟨tv, xv⟩
          apply Prod.ext
          · simp [Pi.add_apply]
          · ext i; simp [Fin.removeNth_apply]
        map_smul' := by
          intro c u
          rcases u with ⟨tc, xc⟩
          apply Prod.ext
          · simp [smul_eq_mul]
          · ext i; simp [Fin.removeNth_apply] }
    have hφψ_on_gen : ∀ (x : Fin (n + 1) → F), x p = a →
        φ (ψ ((1 : F), x)) = ((1 : F), x) := by
      intro x hxp
      apply Prod.ext
      · simp [φ, ψ]
      · dsimp [φ, ψ]
        calc
          Fin.insertNth p (a * (1 : F)) (p.removeNth x) = Fin.insertNth p a (p.removeNth x) := by simp
          _ = Fin.insertNth p (x p) (p.removeNth x) := by rw [hxp]
          _ = x := Fin.insertNth_self_removeNth p x
    have hφS1 : Submodule.map φ S1 ≤ S2 := by
      intro v hv
      rcases Submodule.mem_map.mp hv with ⟨u, hu, rfl⟩
      refine Submodule.span_induction (p := λ w _ => φ w ∈ S2) ?_ ?_ ?_ ?_ hu
      · rintro w ⟨z, hz, rfl⟩
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
        have hxp : x p = a := (Finset.mem_filter.mp hx).2
        have hz_mem : ((1 : F), x) ∈ ((fun (x : Fin (n + 1) → F) => ((1 : F), x)) ''
          ((C.filter fun x => x p = a) : Set (Fin (n + 1) → F))) := ⟨x, hx, rfl⟩
        have hφ_eq : φ ((1 : F), p.removeNth x) = ((1 : F), x) := by
          apply Prod.ext
          · simp [φ]
          · dsimp [φ]
            calc
              Fin.insertNth p (a * (1 : F)) (p.removeNth x) = Fin.insertNth p a (p.removeNth x) := by simp
              _ = Fin.insertNth p (x p) (p.removeNth x) := by rw [hxp]
              _ = x := Fin.insertNth_self_removeNth p x
        rw [hφ_eq]
        exact Submodule.subset_span hz_mem
      · have h0 : φ 0 = 0 := by
          ext <;> simp [φ]
        simpa [h0] using Submodule.zero_mem S2
      · intro x y _ _ hx hy
        have h_add : φ (x + y) = φ x + φ y := by simp
        rw [h_add]
        exact Submodule.add_mem S2 hx hy
      · intro c x _ hx
        have h_smul : φ (c • x) = c • φ x := by simp
        rw [h_smul]
        exact Submodule.smul_mem S2 c hx
    have hψS2 : Submodule.map ψ S2 ≤ S1 := by
      intro v hv
      rcases Submodule.mem_map.mp hv with ⟨u, hu, rfl⟩
      refine Submodule.span_induction (p := λ w _ => ψ w ∈ S1) ?_ ?_ ?_ ?_ hu
      · rintro w ⟨z, hz, rfl⟩
        have hzp : z p = a := (Finset.mem_filter.mp hz).2
        have hz_mem : ((1 : F), p.removeNth z) ∈ ((fun (x : Fin n → F) => ((1 : F), x)) ''
          ((C.filter fun x => x p = a).image (fun x => p.removeNth x) : Set (Fin n → F))) :=
          ⟨p.removeNth z, Finset.mem_image.mpr ⟨z, hz, rfl⟩, rfl⟩
        have hψ_eq : ψ ((1 : F), z) = ((1 : F), p.removeNth z) := by simp [ψ]
        rw [hψ_eq]
        exact Submodule.subset_span hz_mem
      · have h0 : ψ 0 = 0 := by
          ext <;> simp [ψ, Fin.removeNth_apply]
        simpa [h0] using Submodule.zero_mem S1
      · intro x y _ _ hx hy
        have h_add : ψ (x + y) = ψ x + ψ y := by simp
        rw [h_add]
        exact Submodule.add_mem S1 hx hy
      · intro c x _ hx
        have h_smul : ψ (c • x) = c • ψ x := by simp
        rw [h_smul]
        exact Submodule.smul_mem S1 c hx
    let φres : S1 →ₗ[F] S2 :=
      { toFun := λ s => ⟨φ s.val, hφS1 (Submodule.mem_map.mpr ⟨s.val, Submodule.coe_mem s, rfl⟩)⟩
        map_add' := by intro x y; apply Subtype.ext; simp
        map_smul' := by intro c x; apply Subtype.ext; simp }
    let ψres : S2 →ₗ[F] S1 :=
      { toFun := λ s => ⟨ψ s.val, hψS2 (Submodule.mem_map.mpr ⟨s.val, Submodule.coe_mem s, rfl⟩)⟩
        map_add' := by intro x y; apply Subtype.ext; simp
        map_smul' := by intro c x; apply Subtype.ext; simp }
    have hψφ_res : ψres ∘ₗ φres = LinearMap.id := by
      apply LinearMap.ext; intro s
      apply Subtype.ext
      refine Submodule.span_induction (p := λ w _ => ψ (φ w) = w)
        ?_ ?_ ?_ ?_ s.property
      · rintro w ⟨z, hz, rfl⟩
        rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
        have hxp : x p = a := (Finset.mem_filter.mp hx).2
        calc
          ψ (φ ((1 : F), p.removeNth x)) = ψ (φ (ψ ((1 : F), x))) := by simp [φ, ψ]
          _ = ψ ((1 : F), x) := by rw [hφψ_on_gen x hxp]
          _ = ((1 : F), p.removeNth x) := by simp [ψ]
      · have h0 : ψ (φ 0) = 0 := by
          ext <;> simp [φ, ψ, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Fin.removeNth_apply]
        simpa [h0] using Submodule.zero_mem S1
      · intro x y _ _ hx hy
        calc
          ψ (φ (x + y)) = ψ (φ x + φ y) := by simp
          _ = ψ (φ x) + ψ (φ y) := by simp
          _ = x + y := by rw [hx, hy]
      · intro c x _ hx
        calc
          ψ (φ (c • x)) = ψ (c • φ x) := by simp
          _ = c • ψ (φ x) := by simp
          _ = c • x := by rw [hx]
    have hφψ_res : φres ∘ₗ ψres = LinearMap.id := by
      apply LinearMap.ext; intro s
      apply Subtype.ext
      refine Submodule.span_induction (p := λ w _ => φ (ψ w) = w)
        ?_ ?_ ?_ ?_ s.property
      · rintro w ⟨z, hz, rfl⟩
        have hzp : z p = a := (Finset.mem_filter.mp hz).2
        exact hφψ_on_gen z hzp
      · have h0 : φ (ψ 0) = 0 := by
          ext <;> simp [φ, ψ, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, Fin.removeNth_apply]
        simpa [h0] using Submodule.zero_mem S2
      · intro x y _ _ hx hy
        calc
          φ (ψ (x + y)) = φ (ψ x + ψ y) := by simp
          _ = φ (ψ x) + φ (ψ y) := by simp
          _ = x + y := by rw [hx, hy]
      · intro c x _ hx
        calc
          φ (ψ (c • x)) = φ (c • ψ x) := by simp
          _ = c • φ (ψ x) := by simp
          _ = c • x := by rw [hx]
    let e : S1 ≃ₗ[F] S2 :=
      { φres with
        invFun := ψres
        left_inv := by
          intro x
          have := LinearMap.congr_fun hψφ_res x
          simpa using this
        right_inv := by
          intro x
          have := LinearMap.congr_fun hφψ_res x
          simpa using this }
    rw [LinearEquiv.finrank_eq e]
  exact And.intro hcard hrank