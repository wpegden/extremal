import Tablet.Preamble
import Mathlib.LinearAlgebra.Dimension.Finite

-- [TABLET NODE: DualKernelIndependence]
theorem DualKernelIndependence
    (F V : Type) [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (r : Nat)
    (hdim : Module.finrank F V = r)
    (f : Fin r → V →ₗ[F] F)
    (hker : ∀ v : V, (∀ j, f j v = 0) → v = 0) :
    LinearIndependent F f := by
-- BODY
  sorry
