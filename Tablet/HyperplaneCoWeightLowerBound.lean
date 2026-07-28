import Tablet.ExactHyperplaneCoWeightCount
import Tablet.CoWeightLayerSize
import Tablet.HyperplaneAlternatingShape
import Tablet.HyperplaneAlternatingTermBound
import Tablet.UnimodalAlternatingSumBound

-- [TABLET NODE: HyperplaneCoWeightLowerBound]
theorem HyperplaneCoWeightLowerBound
    (F : Type) [Field F] [Fintype F] (r k : Nat) (hk : k ≤ r)
    (v : Fin r → F)
    (hv : 2 ≤ Set.ncard {j : Fin r | v j ≠ 0})
    (hlarge : 2 * (Fintype.card F - 1) * k ≤ r) :
    Fintype.card F * (Fintype.card F - 1) *
        Set.ncard {x : Fin r → F |
          CoWeight x = k ∧ ∑ j, v j * x j = 0} ≥
      (Fintype.card F - 2) *
        CoWeightLayerSize (Fintype.card F) r k := by
-- BODY
  classical
  let q := Fintype.card F
  let i := Set.ncard {j : Fin r | v j ≠ 0}
  let N := Set.ncard {x : Fin r → F |
    CoWeight x = k ∧ ∑ j, v j * x j = 0}
  let L := CoWeightLayerSize q r k
  let C := HyperplaneCorrection q r k i
  have hq2 : 2 ≤ q := by
    dsimp only [q]
    exact Fintype.one_lt_card
  by_cases hqeq : q = 2
  · change q * (q - 1) * N ≥ (q - 2) * L
    simp [hqeq]
  have hq3 : 3 ≤ q := by omega
  have hi2 : 2 ≤ i := hv
  have hir : i ≤ r := by
    dsimp only [i]
    calc
      Set.ncard {j : Fin r | v j ≠ 0} ≤
          Set.ncard (Set.univ : Set (Fin r)) :=
        Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      _ = r := by simp
  have hcastOne : ((q - 1 : Nat) : Int) = (q : Int) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hcastTwo : ((q - 2 : Nat) : Int) = (q : Int) - 2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  let a : Nat → Nat := fun s => HyperplaneAltTerm q r k i s
  obtain ⟨t, ht, hleft, hright⟩ :=
    (HyperplaneAlternatingShape q r k i hq2 hir).2.2
  have hterm :
      ∀ s, s ≤ k → a s ≤ r.choose k * (q - 1) ^ (i - 2) :=
    HyperplaneAlternatingTermBound q r k i hq2 hi2 hir hlarge
  have hcorr :
      (q - 1) * C.natAbs ≤ L := by
    by_cases hlow : i + k ≤ r + 1
    · let A : Int :=
        ∑ s ∈ Finset.range (k + 1), (-1 : Int) ^ s * (a s : Int)
      have hC :
          C = (-1 : Int) ^ i *
              ((q - 1 : Nat) : Int) ^ (r + 1 - i - k) * A := by
        dsimp only [C, A]
        unfold HyperplaneCorrection
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s hs
        have hsk : s ≤ k := by
          have := Finset.mem_range.mp hs
          omega
        have haeq :
            a s =
              i.choose s * (r - i).choose (k - s) * (q - 1) ^ s := by
          simp [a, HyperplaneAltTerm, hsk, hir]
        rw [if_pos ⟨hir, by omega⟩]
        rw [haeq, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, hcastOne]
        rw [show r + 1 + s - i - k = (r + 1 - i - k) + s by omega,
          pow_add, pow_add]
        ring
      have hA :
          A.natAbs ≤ a t :=
        UnimodalAlternatingSumBound a k t ht hleft hright
      rw [hC]
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg,
        Int.natAbs_one, one_pow, one_mul]
      calc
        (q - 1) * ((q - 1) ^ (r + 1 - i - k) * A.natAbs) ≤
            (q - 1) *
              ((q - 1) ^ (r + 1 - i - k) *
                (r.choose k * (q - 1) ^ (i - 2))) := by
          gcongr
          exact hA.trans (hterm t ht)
        _ = L := by
          dsimp only [L, CoWeightLayerSize]
          rw [show r - k = 1 + (r + 1 - i - k) + (i - 2) by omega,
            pow_add, pow_add]
          simp only [pow_one]
          ac_rfl
    · let d := i + k - r - 1
      let b : Nat → Nat := fun s =>
        if d ≤ s ∧ s ≤ k then
          i.choose s * (r - i).choose (k - s) * (q - 1) ^ (s - d)
        else 0
      have hdpos : 0 < d := by
        dsimp only [d]
        omega
      have hfactor (s : Nat) : a s = (q - 1) ^ d * b s := by
        by_cases hsk : s ≤ k
        · by_cases hds : d ≤ s
          · change
              (if s ≤ k ∧ i ≤ r then
                  i.choose s * (r - i).choose (k - s) * (q - 1) ^ s
                else 0) =
                (q - 1) ^ d *
                  (if d ≤ s ∧ s ≤ k then
                    i.choose s * (r - i).choose (k - s) *
                      (q - 1) ^ (s - d)
                  else 0)
            rw [if_pos ⟨hsk, hir⟩, if_pos ⟨hds, hsk⟩]
            have hp :
                (q - 1) ^ s =
                  (q - 1) ^ d * (q - 1) ^ (s - d) := by
              rw [← pow_add]
              congr 1
              omega
            rw [hp]
            ac_rfl
          · have hz : (r - i).choose (k - s) = 0 := by
              apply Nat.choose_eq_zero_of_lt
              dsimp only [d] at hds
              omega
            change
              (if s ≤ k ∧ i ≤ r then
                  i.choose s * (r - i).choose (k - s) * (q - 1) ^ s
                else 0) =
                (q - 1) ^ d *
                  (if d ≤ s ∧ s ≤ k then
                    i.choose s * (r - i).choose (k - s) *
                      (q - 1) ^ (s - d)
                  else 0)
            rw [if_pos ⟨hsk, hir⟩, if_neg (by simp [hds]), hz]
            simp
        · change
            (if s ≤ k ∧ i ≤ r then
                i.choose s * (r - i).choose (k - s) * (q - 1) ^ s
              else 0) =
              (q - 1) ^ d *
                (if d ≤ s ∧ s ≤ k then
                  i.choose s * (r - i).choose (k - s) *
                    (q - 1) ^ (s - d)
                else 0)
          rw [if_neg (by simp [hsk]), if_neg (by simp [hsk])]
          simp
      have hpowpos : 0 < (q - 1) ^ d :=
        pow_pos (by omega) d
      have hbleft : ∀ s, s < t → b s ≤ b (s + 1) := by
        intro s hst
        apply Nat.le_of_mul_le_mul_left _ hpowpos
        simpa only [← hfactor] using hleft s hst
      have hbright : ∀ s, t ≤ s → s < k → b (s + 1) ≤ b s := by
        intro s hts hsk
        apply Nat.le_of_mul_le_mul_left _ hpowpos
        simpa only [← hfactor] using hright s hts hsk
      have hkpos : 0 < k := by omega
      have hr2k : 2 * k ≤ r := by
        calc
          2 * k ≤ 2 * (q - 1) * k := by
            nlinarith
          _ ≤ r := hlarge
      have hdle : d ≤ i - 2 := by
        dsimp only [d]
        omega
      have hbterm :
          b t ≤ r.choose k * (q - 1) ^ (i - 2 - d) := by
        apply Nat.le_of_mul_le_mul_left _ hpowpos
        calc
          (q - 1) ^ d * b t = a t := (hfactor t).symm
          _ ≤ r.choose k * (q - 1) ^ (i - 2) := hterm t ht
          _ = (q - 1) ^ d *
                (r.choose k * (q - 1) ^ (i - 2 - d)) := by
            have hp :
                (q - 1) ^ (i - 2) =
                  (q - 1) ^ d * (q - 1) ^ (i - 2 - d) := by
              rw [← pow_add]
              congr 1
              omega
            rw [hp]
            ac_rfl
      let B : Int :=
        ∑ s ∈ Finset.range (k + 1), (-1 : Int) ^ s * (b s : Int)
      have hC :
          C = (-1 : Int) ^ i * B := by
        dsimp only [C, B]
        unfold HyperplaneCorrection
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s hs
        have hsk : s ≤ k := by
          have := Finset.mem_range.mp hs
          omega
        by_cases hds : d ≤ s
        · rw [if_pos ⟨hir, by
              dsimp only [d] at hds
              omega⟩]
          have hbeq :
              b s =
                i.choose s * (r - i).choose (k - s) *
                  (q - 1) ^ (s - d) := by
            simp [b, hds, hsk]
          rw [hbeq, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, hcastOne]
          rw [show r + 1 + s - i - k = s - d by
            dsimp only [d]
            omega, pow_add]
          ring
        · rw [if_neg (by
              intro hguard
              dsimp only [d] at hds
              omega)]
          simp [b, hds]
      have hB :
          B.natAbs ≤ b t :=
        UnimodalAlternatingSumBound b k t ht hbleft hbright
      rw [hC]
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg,
        Int.natAbs_one, one_pow, one_mul]
      calc
        (q - 1) * B.natAbs ≤
            (q - 1) *
              (r.choose k * (q - 1) ^ (i - 2 - d)) := by
          gcongr
          exact hB.trans hbterm
        _ = L := by
          dsimp only [L, CoWeightLayerSize]
          rw [show r - k = 1 + (i - 2 - d) by
            dsimp only [d]
            omega, pow_add]
          simp only [pow_one]
          ac_rfl
  have hexact :
      (q : Int) * (N : Int) = (L : Int) + C := by
    simpa only [q, i, N, L, C] using
      ExactHyperplaneCoWeightCount F r k hk v
  have hcorrInt :
      ((q : Int) - 1) * |C| ≤ (L : Int) := by
    have hcorrCast :
        (((q - 1) * C.natAbs : Nat) : Int) ≤ (L : Int) :=
      by exact_mod_cast hcorr
    rw [Nat.cast_mul, hcastOne, Int.natCast_natAbs] at hcorrCast
    exact hcorrCast
  have habsLower : -|C| ≤ C := neg_abs_le C
  have hcoefNonneg : 0 ≤ (q : Int) - 1 := by omega
  have hscaledLower :
      -(L : Int) ≤ ((q : Int) - 1) * C := by
    have hmul :=
      mul_le_mul_of_nonneg_left habsLower hcoefNonneg
    nlinarith
  have htargetInt :
      ((q : Int) - 2) * (L : Int) ≤
        (q : Int) * ((q : Int) - 1) * (N : Int) := by
    calc
      ((q : Int) - 2) * (L : Int) ≤
          ((q : Int) - 1) * (L : Int) +
            ((q : Int) - 1) * C := by
        nlinarith
      _ = ((q : Int) - 1) * ((q : Int) * (N : Int)) := by
        rw [hexact]
        ring
      _ = (q : Int) * ((q : Int) - 1) * (N : Int) := by
        ring
  have htargetNat :
      (q - 2) * L ≤ q * (q - 1) * N := by
    rw [← hcastTwo, ← hcastOne] at htargetInt
    exact_mod_cast htargetInt
  change q * (q - 1) * N ≥ (q - 2) * L
  exact htargetNat
