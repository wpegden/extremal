import Tablet.CoWeight
import Tablet.IsProfile
import Tablet.IsProfileUnion
import Tablet.LabelFamily
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Basic

-- [TABLET NODE: LengthMonotonicity]
theorem LengthMonotonicity
    {F : Type} [Field F] {s : Nat} (L : LabelFamily F s)
    (S : Set (Fin s → Nat)) (n : Nat)
    (K : Type) [Field K] [Fintype K] (k : Nat) :
    Set.ncard {x : Fin n → F | IsProfileUnion L S x} ≤
        Set.ncard {x : Fin (n + 1) → F | IsProfileUnion L S x} ∧
      Set.ncard {x : Fin n → K | (Function.support x).ncard ≤ k} ≤
        Set.ncard {x : Fin (n + 1) → K |
          (Function.support x).ncard ≤ k} ∧
      Set.ncard {x : Fin n → K | CoWeight x ≤ k} ≤
        Set.ncard {x : Fin (n + 1) → K | CoWeight x ≤ k} := by
-- BODY
  classical
  let appendZeroF : (Fin n → F) → (Fin (n + 1) → F) :=
    fun x => Fin.snoc x 0
  let appendZeroK : (Fin n → K) → (Fin (n + 1) → K) :=
    fun x => Fin.snoc x 0
  let appendOneK : (Fin n → K) → (Fin (n + 1) → K) :=
    fun x => Fin.snoc x 1
  have append_injective {E : Type} (a : E) :
      Function.Injective
        (fun x : Fin n → E => @Fin.snoc n (fun _ => E) x a) := by
    intro x y hxy
    funext i
    simpa using congrFun hxy i.castSucc
  have filter_snoc_card {E : Type} (p : E → Prop) [DecidablePred p]
      (x : Fin n → E) (a : E) (ha : ¬p a) :
      (Finset.univ.filter fun i =>
        p (@Fin.snoc n (fun _ => E) x a i)).card =
        (Finset.univ.filter fun i => p (x i)).card := by
    symm
    refine Finset.card_bij (fun i _ => i.castSucc) ?_ ?_ ?_
    · intro i hi
      simpa using hi
    · intro i hi j hj hij
      apply Fin.ext
      simpa using congrArg Fin.val hij
    · intro j hj
      cases j using Fin.lastCases with
      | last =>
          simp [ha] at hj
      | cast i =>
          exact ⟨i, by simpa using hj, rfl⟩
  have support_ncard_eq_filter_card {m : Nat} (x : Fin m → K) :
      (Function.support x).ncard =
        (Finset.univ.filter fun i => x i ≠ 0).card := by
    rw [Set.ncard_eq_toFinset_card (Function.support x) (Set.toFinite _)]
    congr 1
    ext i
    simp [Function.mem_support]
  have profile_target_finite :
      {x : Fin (n + 1) → F | IsProfileUnion L S x}.Finite := by
    apply (Set.Finite.pi' fun _ => (Finset.finite_toSet
      (insert 0 (Finset.univ.biUnion fun i => L.labels i)))).subset
    intro x hx j
    rcases hx with ⟨profile, hprofileS, hprofile⟩
    rcases hprofile.2 j with hx_zero | ⟨i, hi⟩
    · simp [hx_zero]
    · simp
      exact Or.inr ⟨i, hi⟩
  constructor
  · apply Set.ncard_le_ncard_of_injOn appendZeroF (ht := profile_target_finite)
    · intro x hx
      rcases hx with ⟨profile, hprofileS, hprofile⟩
      refine ⟨profile, hprofileS, ?_⟩
      unfold IsProfile at hprofile ⊢
      rcases hprofile with ⟨hcounts, hcovered⟩
      constructor
      · intro i
        rw [filter_snoc_card (fun z => z ∈ L.labels i) x 0
          (L.zero_not_mem i)]
        exact hcounts i
      · intro j
        cases j using Fin.lastCases with
        | last =>
            left
            simp [appendZeroF]
        | cast j =>
            simpa [appendZeroF] using hcovered j
    · exact (append_injective (E := F) 0).injOn
  constructor
  · apply Set.ncard_le_ncard_of_injOn appendZeroK
    · intro x hx
      change (Function.support x).ncard ≤ k at hx
      change (Function.support (appendZeroK x)).ncard ≤ k
      rw [support_ncard_eq_filter_card] at hx ⊢
      rw [filter_snoc_card (fun z : K => z ≠ 0) x 0
        (not_ne_iff.mpr rfl)]
      exact hx
    · exact (append_injective (E := K) 0).injOn
  · apply Set.ncard_le_ncard_of_injOn appendOneK
    · intro x hx
      change CoWeight x ≤ k at hx
      change CoWeight (appendOneK x) ≤ k
      unfold CoWeight at hx ⊢
      rw [filter_snoc_card (fun z : K => z = 0) x 1 one_ne_zero]
      exact hx
    · exact (append_injective (E := K) 1).injOn
