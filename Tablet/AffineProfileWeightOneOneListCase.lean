import Tablet.AffineProfileExtremal
import Tablet.AffineRank
import Tablet.AttainableCardinalities
import Tablet.FullProfileConstruction
import Tablet.FullProfileFamily
import Tablet.IsProfile
import Tablet.IsProfileUnion
import Tablet.LabelProduct
import Tablet.OneListWeightOneAffineGeometry
import Tablet.ProfileBaseCount
import Tablet.ProfileMultinomial
import Tablet.SupportRows

-- [TABLET NODE: AffineProfileWeightOneOneListCase]
theorem AffineProfileWeightOneOneListCase
    {F : Type} [Field F]
    (L : LabelFamily F 1) (k : Fin 1 → Nat)
    (hsum : ∑ i, k i = 1)
    (r : Nat) (hr : 3 ≤ r)
    (hlarge : 1 < (L.labels 0).card) :
    AffineProfileExtremal L r {h | h = k} =
        ProfileMultinomial (r - 1) k * LabelProduct L k ∧
      ∀ C : VectorFamily F,
        AffineRank C ≤ r →
        (∀ x ∈ C.columns, IsProfile L k x) →
        C.columns.card = AffineProfileExtremal L r {h | h = k} →
        (SupportRows C).card = r - 1 := by
-- BODY
  classical
  have base_count (n : Nat) :
      ProfileBaseCount L n k = n * (L.labels 0).card := by
    have hk0 : k 0 = 1 := by simpa using hsum
    by_cases hn : n = 0
    · subst n
      simp [ProfileBaseCount, ProfileMultinomial, LabelProduct, hk0]
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      have hnform : n = (n - 1) + 1 := by omega
      simp only [ProfileBaseCount, ProfileMultinomial, hk0, Fin.sum_univ_one,
        if_pos hnpos, LabelProduct, Fin.prod_univ_one, pow_one,
        Nat.multinomial, univ_option, Finset.sum_insertNone,
        Finset.prod_insertNone, Finset.sum_map, Finset.prod_map,
        Nat.factorial_one, mul_one]
      rw [hnform, Nat.factorial_succ,
        Nat.mul_div_left _ (Nat.factorial_pos _)]
      simp
  let target := (L.labels 0).card * (r - 1)
  have htarget :
      target =
        ProfileMultinomial (r - 1) k * LabelProduct L k := by
    have hb := base_count (r - 1)
    change target = ProfileBaseCount L (r - 1) k
    rw [hb, Nat.mul_comm]
  let affineExact : Set Nat :=
    AttainableCardinalities (AffineRank (F := F))
      (fun _ x => IsProfileUnion L {h | h = k} x) r
  have hnonempty : affineExact.Nonempty := by
    refine ⟨0, ?_⟩
    let C : VectorFamily F := { rowCount := 0, columns := ∅ }
    refine ⟨C, ?_, ?_, rfl⟩
    · dsimp [C, AffineRank]
      rw [Finset.coe_empty, Set.image_empty, Submodule.span_empty]
      simp
    · simp [C]
  have hupper : ∀ q ∈ affineExact, q ≤ target := by
    intro q hq
    rcases hq with ⟨C, hCrank, hCprofile, hCcard⟩
    have hp : ∀ x ∈ C.columns, IsProfile L k x := by
      intro x hx
      rcases hCprofile x hx with ⟨h, hh, hhx⟩
      change h = k at hh
      simpa [hh] using hhx
    have hg := OneListWeightOneAffineGeometry L k C hsum hp
    rw [← hCcard]
    by_cases heq : (SupportRows C).card = C.columns.card
    · have hCrankEq := hg.2.2.1 heq
      have hcardr : C.columns.card ≤ r := by
        rw [← hCrankEq]
        exact hCrank
      have hstrict : r < target := by
        dsimp [target]
        have hlambda : 2 ≤ (L.labels 0).card := by omega
        have hmul :
            2 * (r - 1) ≤ (L.labels 0).card * (r - 1) :=
          Nat.mul_le_mul_right (r - 1) hlambda
        have hrlt : r < 2 * (r - 1) := by omega
        exact hrlt.trans_le hmul
      omega
    · have hlt : (SupportRows C).card < C.columns.card := by
        exact lt_of_le_of_ne hg.1 heq
      have hdrank := hg.2.2.2 hlt
      have hd : (SupportRows C).card ≤ r - 1 := by omega
      exact hg.2.1.trans (Nat.mul_le_mul_left _ hd)
  have hbdd : BddAbove affineExact := ⟨target, hupper⟩
  let D := FullProfileFamily L (r - 1) k
  have hDprofile : ∀ x ∈ D.columns, IsProfile L k x := by
    intro x hx
    exact (Finset.mem_filter.mp hx).2
  have hDcard : D.columns.card = target := by
    calc
      D.columns.card = ProfileBaseCount L (r - 1) k := by
        simpa [D, ProfileBaseCount] using
          (FullProfileConstruction L (r - 1) k).1
      _ = (r - 1) * (L.labels 0).card := base_count (r - 1)
      _ = target := by simp [target, Nat.mul_comm]
  have hDrank : AffineRank D ≤ r := by
    have hrank :=
      (FullProfileConstruction L (r - 1) k).2.2.1
        ⟨rfl, ⟨0, hlarge⟩⟩
    have hrpred : r - 1 + 1 = r := by omega
    simpa [D, hrpred] using hrank
  have htarget_mem : target ∈ affineExact := by
    refine ⟨D, hDrank, ?_, hDcard⟩
    intro x hx
    exact ⟨k, rfl, hDprofile x hx⟩
  have hext : AffineProfileExtremal L r {h | h = k} = target := by
    unfold AffineProfileExtremal
    change sSup affineExact = target
    apply le_antisymm
    · exact csSup_le hnonempty hupper
    · exact le_csSup hbdd htarget_mem
  constructor
  · rw [hext, htarget]
  · intro C hCrank hCprofile hCcard
    have hg := OneListWeightOneAffineGeometry L k C hsum hCprofile
    have hnotEq : (SupportRows C).card ≠ C.columns.card := by
      intro heq
      have hCrankEq := hg.2.2.1 heq
      have hcardr : C.columns.card ≤ r := by
        rw [← hCrankEq]
        exact hCrank
      have hstrict : r < target := by
        dsimp [target]
        have hlambda : 2 ≤ (L.labels 0).card := by omega
        have hmul :
            2 * (r - 1) ≤ (L.labels 0).card * (r - 1) :=
          Nat.mul_le_mul_right (r - 1) hlambda
        have hrlt : r < 2 * (r - 1) := by omega
        exact hrlt.trans_le hmul
      rw [hCcard, hext] at hcardr
      omega
    have hlt : (SupportRows C).card < C.columns.card :=
      lt_of_le_of_ne hg.1 hnotEq
    have hdle : (SupportRows C).card ≤ r - 1 := by
      have := hg.2.2.2 hlt
      omega
    have hprod_ge :
        (L.labels 0).card * (r - 1) ≤
          (L.labels 0).card * (SupportRows C).card := by
      calc
        _ = target := by simp [target]
        _ = C.columns.card := by rw [hCcard, hext]
        _ ≤ _ := hg.2.1
    have hdge : r - 1 ≤ (SupportRows C).card :=
      Nat.le_of_mul_le_mul_left hprod_ge (by omega)
    omega
