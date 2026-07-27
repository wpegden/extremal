import Tablet.Preamble
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

-- [TABLET NODE: CoordinateSumZero]
noncomputable def CoordinateSumZero (F : Type) [Field F] (n : Nat) :
    Submodule F (Fin n → F) :=
-- BODY
  LinearMap.ker (Fintype.linearCombination F (fun _ : Fin n => (1 : F)))
