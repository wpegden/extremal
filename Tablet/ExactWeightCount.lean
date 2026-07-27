import Tablet.Preamble
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Basic

-- [TABLET NODE: ExactWeightCount]
theorem ExactWeightCount (F : Type) [Field F] [Fintype F]
    (n k : Nat) :
    Set.ncard {x : Fin n → F | (Function.support x).ncard = k} =
      n.choose k * (Fintype.card F - 1) ^ k := by
-- BODY
  classical
  set q := Fintype.card F with hq
  have h_finite : Set.Finite {x : Fin n → F | (Function.support x).ncard = k} := Set.toFinite _
  rw [Set.ncard_eq_toFinset_card _ h_finite]
  have h_toFinset : h_finite.toFinset = Finset.filter (λ x : Fin n → F => (Function.support x).ncard = k) Finset.univ := by
    ext x; simp [Set.Finite.mem_toFinset]
  rw [h_toFinset]
  set suppFinset := λ (x : Fin n → F) => (Finset.univ : Finset (Fin n)).filter (λ i => x i ≠ 0) with hsupp
  have hcard_support (x : Fin n → F) : (Function.support x).ncard = (suppFinset x).card := by
    have h_fin : Set.Finite (Function.support x) := Set.toFinite _
    rw [Set.ncard_eq_toFinset_card _ h_fin]
    apply congrArg Finset.card
    ext i; simp [Set.Finite.mem_toFinset, Function.mem_support, suppFinset]
  have h_goal : Finset.card (Finset.filter (λ x : Fin n → F => (Function.support x).ncard = k) Finset.univ) =
      Finset.card (Finset.filter (λ x : Fin n → F => (suppFinset x).card = k) Finset.univ) := by
    apply congrArg Finset.card
    ext x; simp [hcard_support x]
  rw [h_goal]
  have h_maps_to : Set.MapsTo suppFinset 
      (Finset.filter (λ x : Fin n → F => (suppFinset x).card = k) Finset.univ : Set (Fin n → F))
      (Finset.powersetCard k (Finset.univ : Finset (Fin n))) := by
    intro x hx
    have hx' := Finset.mem_filter.mp hx
    have hcard : (suppFinset x).card = k := hx'.2
    have hsub : suppFinset x ⊆ Finset.univ := Finset.subset_univ _
    apply Finset.mem_powersetCard.mpr
    exact ⟨hsub, hcard⟩
  rw [Finset.card_eq_sum_card_fiberwise h_maps_to]
  have h_card_nonzero : Fintype.card {z : F // z ≠ 0} = q - 1 := by
    have h_total : Fintype.card F = q := rfl
    rw [Fintype.card_subtype_compl (λ z => z = 0)]
    simp [h_total, q]
  have h_fiber_card (A : Finset (Fin n)) : 
      Finset.card (Finset.filter (λ x : Fin n → F => suppFinset x = A) Finset.univ) = (q - 1) ^ A.card := by
    let S := {x : Fin n → F // suppFinset x = A}
    let T := (↥A) → {z : F // z ≠ 0}
    have hS_card : Fintype.card S = Finset.card (Finset.filter (λ x : Fin n → F => suppFinset x = A) Finset.univ) := by
      apply Fintype.card_of_subtype (Finset.filter (λ x : Fin n → F => suppFinset x = A) Finset.univ)
      intro x; simp
    have hT_card : Fintype.card T = (q - 1) ^ A.card := by
      calc
        Fintype.card T = Fintype.card ((↥A) → {z : F // z ≠ 0}) := rfl
        _ = (Fintype.card {z : F // z ≠ 0}) ^ (Fintype.card (↥A)) := by
          rw [Fintype.card_pi]
          simp
        _ = (q - 1) ^ A.card := by
          simp [h_card_nonzero, Fintype.card_fin]
    let f : S → T := λ x i => ⟨x.1 i.1, by
      have hmem : i.1 ∈ suppFinset x.1 := by
        have hA : i.1 ∈ A := i.2
        rw [x.2]
        exact hA
      have hx_ne_zero : x.1 i.1 ≠ 0 := by
        have : i.1 ∈ (Finset.univ : Finset (Fin n)).filter (λ j => x.1 j ≠ 0) := by
          dsimp [suppFinset] at hmem
          exact hmem
        rcases Finset.mem_filter.mp this with ⟨_, h⟩
        exact h
      exact hx_ne_zero⟩
    let g : T → S := λ f => ⟨λ i => if hi : i ∈ A then (f ⟨i, hi⟩).1 else 0, by
      ext i
      dsimp [suppFinset]
      by_cases hi : i ∈ A
      · simp [hi]
        exact (f ⟨i, hi⟩).2
      · simp [hi]⟩
    have h_equiv : S ≃ T := by
      apply Equiv.ofBijective f
      constructor
      · intro x y h
        have h_eq_on_A : ∀ (i : ↥A), f x i = f y i := by
          intro i; exact congrArg (λ z : T => z i) h
        apply Subtype.ext
        ext i
        dsimp [f] at h_eq_on_A
        by_cases hi : i ∈ A
        · have hval := congrArg Subtype.val (h_eq_on_A ⟨i, hi⟩)
          simpa using hval
        · have hx0 : x.1 i = 0 := by
            have hsupp : suppFinset x.1 = A := x.2
            have hi_not_supp : i ∉ suppFinset x.1 := by rw [hsupp]; exact hi
            dsimp [suppFinset] at hi_not_supp
            simpa using hi_not_supp
          have hy0 : y.1 i = 0 := by
            have hsupp : suppFinset y.1 = A := y.2
            have hi_not_supp : i ∉ suppFinset y.1 := by rw [hsupp]; exact hi
            dsimp [suppFinset] at hi_not_supp
            simpa using hi_not_supp
          rw [hx0, hy0]
      · intro y
        refine ⟨g y, ?_⟩
        ext i
        dsimp [f, g]
        have hi : i.1 ∈ A := i.2
        simp [hi, suppFinset]
    calc
      Finset.card (Finset.filter (λ x : Fin n → F => suppFinset x = A) Finset.univ) = Fintype.card S := by
        rw [hS_card]
      _ = Fintype.card T := Fintype.card_congr h_equiv
      _ = (q - 1) ^ A.card := hT_card
  have h_inner (b : Finset (Fin n)) (hb : b ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n))) :
      ((Finset.filter (λ x : Fin n → F => (suppFinset x).card = k) Finset.univ).filter (λ a : Fin n → F => suppFinset a = b)).card = (q - 1) ^ k := by
    have hb_mem := Finset.mem_powersetCard.mp hb
    have hb_card : b.card = k := hb_mem.2
    have h_filter_eq : (Finset.filter (λ x : Fin n → F => (suppFinset x).card = k) Finset.univ).filter (λ a : Fin n → F => suppFinset a = b) =
        Finset.filter (λ a : Fin n → F => suppFinset a = b) Finset.univ := by
      ext a
      simp [Finset.mem_filter]
      intro hsupp
      rw [hsupp]
      exact hb_card
    rw [h_filter_eq, h_fiber_card b, hb_card]
  rw [Finset.sum_congr rfl h_inner]
  have h_card_powerset : Finset.card (Finset.powersetCard k (Finset.univ : Finset (Fin n))) = n.choose k := by
    simp [hq]
  calc
    ∑ b ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), (q - 1) ^ k
        = (Finset.card (Finset.powersetCard k (Finset.univ : Finset (Fin n)))) • ((q - 1) ^ k) := by
      simp [Finset.sum_const]
    _ = (n.choose k) • ((q - 1) ^ k) := by simp [h_card_powerset]
    _ = n.choose k * (q - 1) ^ k := by simp