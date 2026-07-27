import Tablet.AffineRank
import Tablet.LinearRank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

-- [TABLET NODE: AffineRankSandwich]
theorem AffineRankSandwich {F : Type} [Field F] (C : VectorFamily F) :
    LinearRank C ≤ AffineRank C ∧ AffineRank C ≤ LinearRank C + 1 := by
-- BODY
  classical
  let U : Submodule F (Fin C.rowCount → F) :=
    Submodule.span F (C.columns : Set (Fin C.rowCount → F))
  let A : Submodule F (F × (Fin C.rowCount → F)) :=
    Submodule.span F
      ((fun x : Fin C.rowCount → F => ((1 : F), x)) ''
        (C.columns : Set (Fin C.rowCount → F)))
  let projection : (F × (Fin C.rowCount → F)) →ₗ[F]
      (Fin C.rowCount → F) :=
    LinearMap.snd F F (Fin C.rowCount → F)
  let originLine : Submodule F (F × (Fin C.rowCount → F)) :=
    Submodule.span F {((1 : F), (0 : Fin C.rowCount → F))}
  let embedded : Submodule F (F × (Fin C.rowCount → F)) :=
    U.map (LinearMap.inr F F (Fin C.rowCount → F))
  change Module.finrank F U ≤ Module.finrank F A ∧
    Module.finrank F A ≤ Module.finrank F U + 1
  have hprojection : A.map projection = U := by
    dsimp [A, U, projection]
    rw [Submodule.map_span]
    congr 1
    ext x
    simp
  have hlower : Module.finrank F U ≤ Module.finrank F A := by
    rw [← hprojection]
    exact Submodule.finrank_map_le projection A
  have hcontain : A ≤ originLine ⊔ embedded := by
    rw [Submodule.span_le]
    rintro y ⟨x, hx, rfl⟩
    have horigin :
        ((1 : F), (0 : Fin C.rowCount → F)) ∈ originLine := by
      exact Submodule.subset_span (Set.mem_singleton _)
    have hxU : x ∈ U := Submodule.subset_span hx
    have hembedded :
        ((0 : F), x) ∈ embedded := by
      exact ⟨x, hxU, rfl⟩
    have horigin' :
        ((1 : F), (0 : Fin C.rowCount → F)) ∈ originLine ⊔ embedded :=
      (show originLine ≤ originLine ⊔ embedded from le_sup_left) horigin
    have hembedded' : ((0 : F), x) ∈ originLine ⊔ embedded :=
      (show embedded ≤ originLine ⊔ embedded from le_sup_right) hembedded
    simpa using (originLine ⊔ embedded).add_mem horigin' hembedded'
  have horigin_finrank : Module.finrank F originLine = 1 := by
    dsimp [originLine]
    apply finrank_span_singleton
    simp
  have hembedded_finrank :
      Module.finrank F embedded ≤ Module.finrank F U := by
    dsimp [embedded]
    exact Submodule.finrank_map_le
      (LinearMap.inr F F (Fin C.rowCount → F)) U
  constructor
  · exact hlower
  · calc
      Module.finrank F A ≤ Module.finrank F
          (originLine ⊔ embedded :
            Submodule F (F × (Fin C.rowCount → F))) :=
        Submodule.finrank_mono hcontain
      _ ≤ Module.finrank F originLine + Module.finrank F embedded :=
        Submodule.finrank_add_le_finrank_add_finrank originLine embedded
      _ ≤ 1 + Module.finrank F U := by
        exact Nat.add_le_add (Nat.le_of_eq horigin_finrank) hembedded_finrank
      _ = Module.finrank F U + 1 := Nat.add_comm _ _
