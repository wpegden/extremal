import Tablet.Preamble
import Mathlib.Tactic

-- [TABLET NODE: FinsetSummandEquality]
theorem FinsetSummandEquality
    {ι : Type} [DecidableEq ι]
    (S : Finset ι) (f g : ι → Nat)
    (hle : ∀ i ∈ S, f i ≤ g i)
    (hsum : ∑ i ∈ S, f i = ∑ i ∈ S, g i)
    {i : ι} (hi : i ∈ S) :
    f i = g i := by
-- BODY
  have hrest :
      ∑ j ∈ S.erase i, f j ≤ ∑ j ∈ S.erase i, g j := by
    exact Finset.sum_le_sum fun j hj =>
      hle j (Finset.mem_of_mem_erase hj)
  have hf : (∑ j ∈ S.erase i, f j) + f i = ∑ j ∈ S, f j :=
    S.sum_erase_add f hi
  have hg : (∑ j ∈ S.erase i, g j) + g i = ∑ j ∈ S, g j :=
    S.sum_erase_add g hi
  have hii : f i ≤ g i := hle i hi
  omega
