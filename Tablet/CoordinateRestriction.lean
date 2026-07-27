import Tablet.LinearRank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas

-- [TABLET NODE: CoordinateRestriction]
theorem CoordinateRestriction {F : Type} [Field F] (C : VectorFamily F) :
    ∃ f : Fin (LinearRank C) → Fin C.rowCount,
      Function.Injective f ∧
      Function.Injective
        (fun x :
          Submodule.span F (C.columns : Set (Fin C.rowCount → F)) =>
          fun i => (x.1 : Fin C.rowCount → F) (f i)) := by
-- BODY
  classical
  let W := Submodule.span F (C.columns : Set (Fin C.rowCount → F))
  let coord : Fin C.rowCount → Module.Dual F W :=
    fun i => W.subtype.dualMap ((Pi.basisFun F (Fin C.rowCount)).dualBasis i)
  have coord_apply (i : Fin C.rowCount) (x : W) :
      coord i x = x.1 i := by
    simp [coord]
  have coord_span : Submodule.span F (Set.range coord) = ⊤ := by
    rw [show Set.range coord =
        W.subtype.dualMap '' Set.range (Pi.basisFun F (Fin C.rowCount)).dualBasis by
      ext phi
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨(Pi.basisFun F (Fin C.rowCount)).dualBasis i, ⟨i, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, rfl⟩]
    rw [Submodule.span_image, Module.Basis.span_eq, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr
      (LinearMap.dualMap_surjective_of_injective W.injective_subtype)
  have rank_span :
      Module.finrank F (Submodule.span F (Set.range coord)) = LinearRank C := by
    rw [coord_span, finrank_top, Subspace.dual_finrank_eq]
    rfl
  have selection :=
    Submodule.exists_fun_fin_finrank_span_eq F (Set.range coord)
  rw [rank_span] at selection
  obtain ⟨ell, hell_coord, hell_span, hell_independent⟩ := selection
  let f : Fin (LinearRank C) → Fin C.rowCount :=
    fun i => Classical.choose (hell_coord i)
  have hf_spec (i : Fin (LinearRank C)) : coord (f i) = ell i :=
    Classical.choose_spec (hell_coord i)
  refine ⟨f, ?_, ?_⟩
  · intro i j hij
    apply hell_independent.injective
    rw [← hf_spec i, ← hf_spec j, hij]
  · intro x y hxy
    apply Module.eval_apply_injective F
    apply LinearMap.ext_on (hell_span.trans coord_span)
    rintro _ ⟨i, rfl⟩
    simp only [Module.Dual.eval_apply]
    rw [← hf_spec i]
    rw [coord_apply]
    rw [coord_apply]
    exact congrFun hxy i
