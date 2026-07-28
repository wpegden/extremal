import Tablet.Preamble
import Mathlib.Data.Set.Card

-- [TABLET NODE: WeightedZeroSetLYM]
theorem WeightedZeroSetLYM
    (F : Type) [Field F] [Fintype F] (r : Nat)
    (B : Finset (Fin r → F))
    (hanti : ∀ x ∈ B, ∀ y ∈ B,
      ({j : Fin r | x j = 0} : Set (Fin r)) ⊂
          {j : Fin r | y j = 0} →
        False) :
    (∑ i ∈ Finset.range (r + 1),
        ((B.filter fun x => (Function.support x).ncard = i).card : Rat) /
          ((r.choose i * (Fintype.card F - 1) ^ i : Nat) : Rat)) ≤
      1 := by
-- BODY
  classical
  let supp : (Fin r → F) → Finset (Fin r) :=
    fun x => Finset.univ.filter fun j => x j ≠ 0
  let A : Finset (Finset (Fin r)) := B.image supp
  have hsupp_mem (x : Fin r → F) (j : Fin r) :
      j ∈ supp x ↔ x j ≠ 0 := by
    simp [supp]
  have hsupp_card (x : Fin r → F) :
      (supp x).card = (Function.support x).ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext j
    simp [supp, Function.mem_support]
  have hA : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin r))) := by
    intro S hS T hT hne hST
    rw [Finset.mem_coe, Finset.mem_image] at hS hT
    obtain ⟨x, hxB, rfl⟩ := hS
    obtain ⟨y, hyB, rfl⟩ := hT
    apply hanti y hyB x hxB
    have hstrict : supp x ⊂ supp y :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hST, hne⟩
    rw [Finset.ssubset_iff_subset_ne] at hstrict
    constructor
    · intro j hj
      simp only [Set.mem_setOf_eq] at hj ⊢
      by_contra hxj
      have hxmem : j ∈ supp x := (hsupp_mem x j).mpr hxj
      have hymem : j ∈ supp y := hstrict.1 hxmem
      exact (hsupp_mem y j).mp hymem hj
    · intro hzero
      apply hstrict.2
      apply Finset.Subset.antisymm hstrict.1
      intro j hj
      apply (hsupp_mem x j).mpr
      intro hxj
      have hyj : y j = 0 := by
        apply hzero
        exact hxj
      exact (hsupp_mem y j).mp hj hyj
  have hfiber (S : Finset (Fin r)) :
      (B.filter fun x => supp x = S).card ≤
        (Fintype.card F - 1) ^ S.card := by
    calc
      (B.filter fun x => supp x = S).card ≤
          (S.pi fun _ => (Finset.univ.erase 0 : Finset F)).card := by
        apply Finset.card_le_card_of_injOn
          (fun x => fun (j : Fin r) (_ : j ∈ S) => x j)
        · intro x hx
          rw [Finset.mem_coe, Finset.mem_filter] at hx
          rw [Finset.mem_coe, Finset.mem_pi]
          intro j hj
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          rw [← hsupp_mem x j, hx.2]
          exact hj
        · intro x hx y hy hxy
          rw [Finset.mem_coe, Finset.mem_filter] at hx hy
          funext j
          by_cases hj : j ∈ S
          · exact congrFun (congrFun hxy j) hj
          · have hxj : x j = 0 := by
              by_contra h
              apply hj
              rw [← hx.2]
              exact (hsupp_mem x j).mpr h
            have hyj : y j = 0 := by
              by_contra h
              apply hj
              rw [← hy.2]
              exact (hsupp_mem y j).mpr h
            rw [hxj, hyj]
      _ = (Fintype.card F - 1) ^ S.card := by
        simp
  have hlayer (i : Nat) :
      (B.filter fun x => (Function.support x).ncard = i).card ≤
        (A.slice i).card * (Fintype.card F - 1) ^ i := by
    rw [Finset.card_eq_sum_card_fiberwise (f := supp) (t := A.slice i) (s :=
      B.filter fun x => (Function.support x).ncard = i) (by
        intro x hx
        rw [Finset.mem_coe, Finset.mem_filter] at hx
        rw [Finset.mem_coe, Finset.mem_slice]
        exact ⟨Finset.mem_image_of_mem supp hx.1, (hsupp_card x).trans hx.2⟩)]
    calc
      (∑ S ∈ A.slice i,
          ((B.filter fun x => (Function.support x).ncard = i).filter
            fun x => supp x = S).card) ≤
          ∑ S ∈ A.slice i, (Fintype.card F - 1) ^ i := by
        apply Finset.sum_le_sum
        intro S hS
        have hsub :
            ((B.filter fun x => (Function.support x).ncard = i).filter
                fun x => supp x = S) ⊆
              B.filter fun x => supp x = S := by
          intro x hx
          simp only [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1.1, hx.2⟩
        calc
          ((B.filter fun x => (Function.support x).ncard = i).filter
              fun x => supp x = S).card ≤
              (B.filter fun x => supp x = S).card :=
            Finset.card_le_card hsub
          _ ≤ (Fintype.card F - 1) ^ S.card := hfiber S
          _ = (Fintype.card F - 1) ^ i := by
            rw [(Finset.mem_slice.mp hS).2]
      _ = (A.slice i).card * (Fintype.card F - 1) ^ i := by
        simp
  have hq : 0 < Fintype.card F - 1 :=
    Nat.sub_pos_of_lt Fintype.one_lt_card
  have hterm (i : Nat) (hi : i ∈ Finset.range (r + 1)) :
      ((B.filter fun x => (Function.support x).ncard = i).card : Rat) /
          ((r.choose i * (Fintype.card F - 1) ^ i : Nat) : Rat) ≤
        ((A.slice i).card : Rat) / (r.choose i : Rat) := by
    have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hc : 0 < r.choose i := Nat.choose_pos hir
    have hqp : 0 < (Fintype.card F - 1) ^ i := pow_pos hq i
    rw [div_le_div_iff₀]
    · norm_cast
      simpa [mul_assoc, mul_left_comm, mul_comm] using
        Nat.mul_le_mul_left (r.choose i) (hlayer i)
    · exact_mod_cast Nat.mul_pos hc hqp
    · exact_mod_cast hc
  calc
    (∑ i ∈ Finset.range (r + 1),
        ((B.filter fun x => (Function.support x).ncard = i).card : Rat) /
          ((r.choose i * (Fintype.card F - 1) ^ i : Nat) : Rat)) ≤
        ∑ i ∈ Finset.range (r + 1),
          ((A.slice i).card : Rat) / (r.choose i : Rat) := by
      exact Finset.sum_le_sum fun i hi => hterm i hi
    _ ≤ 1 := by
      simpa only [Fintype.card_fin] using
        (Finset.lubell_yamamoto_meshalkin_inequality_sum_card_div_choose
          (𝕜 := Rat) hA)
