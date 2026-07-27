import Tablet.Preamble
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Perm.DomMulAct

open scoped BigOperators Nat

-- [TABLET NODE: DependentFunctionFiberCount]
theorem DependentFunctionFiberCount
    {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι]
    (β : ι → Type*) [∀ i, Fintype (β i)]
    (k : ι → Nat) (hsum : ∑ i, k i = Fintype.card α) :
    Fintype.card
        {f : α → Σ i, β i //
          ∀ i, (Finset.univ.filter fun a => (f a).1 = i).card = k i} =
      Nat.multinomial Finset.univ k *
        ∏ i, (Fintype.card (β i)) ^ k i := by
-- BODY
  classical
  have categoryFiberCount
      (h : ι → Nat) (hhsum : ∑ i, h i = Fintype.card α) :
      Fintype.card
          {f : α → ι //
            ∀ i, (Finset.univ.filter fun a => f a = i).card = h i} =
        Nat.multinomial Finset.univ h := by
    let e : (Σ i, Fin (h i)) ≃ α :=
      Fintype.equivOfCardEq
        (by simpa [Fintype.card_sigma] using hhsum)
    let f₀ : α → ι := fun a => (e.symm a).1
    have hfiber (i : ι) :
        Fintype.card {a : α // f₀ a = i} = h i := by
      let ei :
          {a : α // f₀ a = i} ≃ Fin (h i) :=
        (e.symm.subtypeEquiv (fun a => by rfl)).trans
          (Equiv.sigmaSubtype i)
      simpa using Fintype.card_congr ei
    have hf₀ (i : ι) :
        (Finset.univ.filter fun a => f₀ a = i).card = h i := by
      rw [← hfiber i]
      symm
      apply Fintype.card_of_subtype
      intro a
      simp
    let P : (α → ι) → Prop :=
      fun f =>
        ∀ i, (Finset.univ.filter fun a => f a = i).card = h i
    have horbit :
        MulAction.orbit ((Equiv.Perm α)ᵈᵐᵃ) f₀ = {f | P f} := by
      ext f
      constructor
      · rintro ⟨g, rfl⟩
        intro i
        rw [← hf₀ i]
        apply Finset.card_bij
          (fun a _ => (DomMulAct.mk.symm g) a)
        · intro a ha
          simpa [f₀, DomMulAct.smul_apply] using ha
        · intro a _ b _ hab
          exact (DomMulAct.mk.symm g).injective hab
        · intro b hb
          refine ⟨(DomMulAct.mk.symm g).symm b, ?_, by simp⟩
          simpa [f₀, DomMulAct.smul_apply] using hb
      · intro hf
        have hcard (i : ι) :
            Fintype.card {a : α // f a = i} =
              Fintype.card {a : α // f₀ a = i} := by
          rw [hfiber i]
          rw [← hf i]
          apply Fintype.card_of_subtype
          intro a
          simp
        let p : Equiv.Perm α :=
          Equiv.ofFiberEquiv
            (fun i => Fintype.equivOfCardEq (hcard i))
        refine ⟨DomMulAct.mk p, ?_⟩
        funext a
        exact Equiv.ofFiberEquiv_map
          (fun i => Fintype.equivOfCardEq (hcard i)) a
    letI : Fintype ((Equiv.Perm α)ᵈᵐᵃ) :=
      Fintype.ofEquiv (Equiv.Perm α) DomMulAct.mk
    have hpermcard :
        Fintype.card ((Equiv.Perm α)ᵈᵐᵃ) =
          (Fintype.card α)! := by
      rw [Fintype.card_congr DomMulAct.mk.symm]
      exact Fintype.card_perm
    have hstab :
        Fintype.card
            (MulAction.stabilizer ((Equiv.Perm α)ᵈᵐᵃ) f₀) =
          ∏ i, (h i)! := by
      calc
        Fintype.card
            (MulAction.stabilizer ((Equiv.Perm α)ᵈᵐᵃ) f₀) =
            Fintype.card
              {g : Equiv.Perm α // f₀ ∘ g = f₀} := by
          apply Fintype.card_congr
          exact Equiv.subtypeEquiv DomMulAct.mk.symm (fun g => by
            simp only [MulAction.mem_stabilizer_iff]
            rfl)
        _ = ∏ i, (Fintype.card {a : α // f₀ a = i})! :=
          DomMulAct.stabilizer_card f₀
        _ = ∏ i, (h i)! := by
          apply Finset.prod_congr rfl
          intro i _
          rw [hfiber i]
    have horbit_mul :
        Fintype.card
              (MulAction.orbit ((Equiv.Perm α)ᵈᵐᵃ) f₀) *
            ∏ i, (h i)! =
          (Fintype.card α)! := by
      rw [← hstab]
      rw [← hpermcard]
      exact
        MulAction.card_orbit_mul_card_stabilizer_eq_card_group
          ((Equiv.Perm α)ᵈᵐᵃ) f₀
    have hmulti :
        (∏ i, (h i)!) * Nat.multinomial Finset.univ h =
          (Fintype.card α)! := by
      rw [Nat.multinomial_spec]
      congr 1
    have hcard_orbit :
        Fintype.card
            (MulAction.orbit ((Equiv.Perm α)ᵈᵐᵃ) f₀) =
          Nat.multinomial Finset.univ h := by
      apply Nat.eq_of_mul_eq_mul_right
        (m := ∏ i, (h i)!)
      · exact Finset.prod_pos fun _ _ => Nat.factorial_pos _
      · simpa [mul_comm] using horbit_mul.trans hmulti.symm
    calc
      Fintype.card {f : α → ι // P f} =
          Fintype.card
            (MulAction.orbit ((Equiv.Perm α)ᵈᵐᵃ) f₀) := by
        apply Fintype.card_congr
        exact Equiv.setCongr horbit.symm
      _ = Nat.multinomial Finset.univ h := hcard_orbit
  let P : (α → ι) → Prop :=
    fun f =>
      ∀ i, (Finset.univ.filter fun a => f a = i).card = k i
  let split :
      (α → Σ i, β i) ≃ Σ c : α → ι, ∀ a, β (c a) :=
  {
    toFun f := ⟨fun a => (f a).1, fun a => (f a).2⟩
    invFun f := fun a => ⟨f.1 a, f.2 a⟩
    left_inv f := by
      funext a
      exact Sigma.eta (f a)
    right_inv f := by
      rcases f with ⟨c, values⟩
      rfl
  }
  let exactSplit :
      {f : α → Σ i, β i // P (fun a => (f a).1)} ≃
        Σ c : {c : α → ι // P c}, ∀ a, β (c.1 a) :=
    (split.subtypeEquiv (fun _ => Iff.rfl)).trans
      (Equiv.subtypeSigmaEquiv
        (fun c : α → ι => ∀ a, β (c a)) P)
  have hfiberCard (c : {c : α → ι // P c}) (i : ι) :
      Fintype.card {a : α // c.1 a = i} = k i := by
    rw [← c.2 i]
    apply Fintype.card_of_subtype
    intro a
    simp
  have hvalueCard (c : {c : α → ι // P c}) :
      Fintype.card (∀ a, β (c.1 a)) =
        ∏ i, (Fintype.card (β i)) ^ k i := by
    rw [Fintype.card_pi]
    rw [← Fintype.prod_fiberwise' c.1
      (fun i => Fintype.card (β i))]
    apply Finset.prod_congr rfl
    intro i _
    simp only [Finset.prod_const, Finset.card_univ,
      hfiberCard c i]
  calc
    Fintype.card
        {f : α → Σ i, β i //
          ∀ i, (Finset.univ.filter fun a => (f a).1 = i).card =
            k i} =
        Fintype.card
          (Σ c : {c : α → ι // P c}, ∀ a, β (c.1 a)) :=
      Fintype.card_congr exactSplit
    _ = ∑ c : {c : α → ι // P c},
          Fintype.card (∀ a, β (c.1 a)) :=
      Fintype.card_sigma
    _ = ∑ _c : {c : α → ι // P c},
          ∏ i, (Fintype.card (β i)) ^ k i := by
      apply Finset.sum_congr rfl
      intro c _
      exact hvalueCard c
    _ = Fintype.card {c : α → ι // P c} *
          ∏ i, (Fintype.card (β i)) ^ k i := by
      simp
    _ = Nat.multinomial Finset.univ k *
          ∏ i, (Fintype.card (β i)) ^ k i := by
      rw [categoryFiberCount k hsum]
