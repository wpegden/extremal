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
  -- Define T: V → (Fin r → F)
  let T : V →ₗ[F] (Fin r → F) :=
    LinearMap.pi (fun j => f j)
  have hT_ker_eq_bot : LinearMap.ker T = ⊥ := by
    ext x
    constructor
    · intro hx
      rw [LinearMap.mem_ker] at hx
      have h_all : ∀ j, f j x = 0 := by
        intro j
        have := congrArg (fun g => g j) hx
        simpa [T, LinearMap.pi_apply] using this
      have hx0 : x = 0 := hker x h_all
      rw [hx0]
      exact Submodule.zero_mem _
    · intro hx
      rw [Submodule.mem_bot] at hx
      rcases hx with rfl
      simp [T, LinearMap.pi_apply]
  have hT_inj : Function.Injective T :=
    LinearMap.ker_eq_bot.mp hT_ker_eq_bot
  have h_finrank_pi : Module.finrank F (Fin r → F) = r := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have h_finrank_range_T : Module.finrank F (LinearMap.range T) = r := by
    have h := LinearMap.finrank_range_add_finrank_ker T
    rw [hT_ker_eq_bot, finrank_bot, add_zero, hdim] at h
    exact h
  have h_range_eq_top : LinearMap.range T = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by
      rw [h_finrank_range_T, h_finrank_pi])
  have hT_surj : Function.Surjective T := by
    intro y
    have hy : y ∈ LinearMap.range T := by
      rw [h_range_eq_top]
      exact Submodule.mem_top
    rcases hy with ⟨x, hx⟩
    exact ⟨x, hx⟩
  -- Choose v_i with T(v_i) = e_i (standard basis vector)
  let e : Fin r → (Fin r → F) := fun i j => if j = i then 1 else 0
  have h_exists_v : ∀ i, ∃ v, T v = e i := by
    intro i
    apply hT_surj
  choose v hv using h_exists_v
  -- Now prove linear independence
  -- The LinearIndependent definition: Injective (Finsupp.linearCombination F f)
  intro x y h
  ext i
  have h_eval : (Finsupp.linearCombination F f x) (v i) = (Finsupp.linearCombination F f y) (v i) := by
    rw [h]
  -- Rewrite Finsupp.linearCombination_apply: it gives a sum expression
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply] at h_eval
  -- h_eval: (x.sum fun i a => a • f i) (v i) = (y.sum fun i a => a • f i) (v i)
  -- Now we need to apply the sum to (v i)
  -- Let's rewrite the sum applications using Finsupp.sum_apply or similar
  -- Actually, Finsupp.sum is a linear map, so we can use map_sum
  -- (x.sum fun j a => a • f j) is a linear map, and we apply it to (v i)
  -- We can rewrite using Finsupp.sum_apply or just expand
  -- Let's use: simpa [Finsupp.sum, map_sum, LinearMap.smul_apply] using h_eval
  -- But first, let's understand the goal better
  -- h_eval: (x.sum fun i a => a • f i) (v i) = (y.sum fun i a => a • f i) (v i)
  -- We want: x i = y i
  -- Let's rewrite the sum applications
  have h_left : (x.sum fun j a => a • f j) (v i) = (x.sum fun j a => a • (f j (v i))) := by
    simp [Finsupp.sum, map_sum, LinearMap.smul_apply]
  have h_right : (y.sum fun j a => a • f j) (v i) = (y.sum fun j a => a • (f j (v i))) := by
    simp [Finsupp.sum, map_sum, LinearMap.smul_apply]
  rw [h_left, h_right] at h_eval
  -- h_eval: (x.sum fun j a => a • (f j (v i))) = (y.sum fun j a => a • (f j (v i)))
  -- Now we need to relate f j (v i) to e i j
  have h_fj_vi : ∀ j, f j (v i) = e i j := by
    intro j
    -- hv i : T (v i) = e i
    -- T = pi f, so (T (v i)) j = f j (v i)
    -- So f j (v i) = (T (v i)) j = (e i) j
    calc
      f j (v i) = (T (v i)) j := by
        simp [T, LinearMap.pi_apply]
      _ = e i j := by rw [hv i]
  simp_rw [h_fj_vi] at h_eval
  -- h_eval: (x.sum fun j a => a • (e i j)) = (y.sum fun j a => a • (e i j))
  -- Now e i j = (if j = i then 1 else 0)
  -- So x.sum (fun j a => a • (if j = i then 1 else 0))
  -- = x.sum (fun j a => (if j = i then a else 0))
  -- = (if i ∈ x.support then x i else 0)
  -- Let's do this step by step
  have h_smul_ite : ∀ j a, a • (e i j) = (if j = i then a else (0 : F)) := by
    intro j a
    dsimp [e]
    split_ifs with hji
    · simp [hji]
    · simp [hji]
  simp_rw [h_smul_ite] at h_eval
  -- h_eval: (x.sum fun j a => (if j = i then a else 0)) = (y.sum fun j a => (if j = i then a else 0))
  -- Now use Finsupp.sum_ite_eq' on both sides
  rw [Finsupp.sum_ite_eq' x i] at h_eval
  rw [Finsupp.sum_ite_eq' y i] at h_eval
  -- h_eval: (if i ∈ x.support then x i else 0) = (if i ∈ y.support then y i else 0)
  by_cases hi_x : i ∈ x.support
  · rw [if_pos hi_x] at h_eval
    by_cases hi_y : i ∈ y.support
    · rw [if_pos hi_y] at h_eval
      -- h_eval: x i = y i
      exact h_eval
    · rw [if_neg hi_y] at h_eval
      -- h_eval: x i = 0
      -- And y i = 0 from hi_y
      have hy0 : y i = 0 := by
        contrapose! hi_y
        rw [Finsupp.mem_support_iff]
        exact hi_y
      rw [hy0, h_eval]
  · rw [if_neg hi_x] at h_eval
    -- h_eval: 0 = (if i ∈ y.support then y i else 0)
    -- x i = 0 from hi_x
    have hx0 : x i = 0 := by
      contrapose! hi_x
      rw [Finsupp.mem_support_iff]
      exact hi_x
    rw [hx0]
    by_cases hi_y : i ∈ y.support
    · rw [if_pos hi_y] at h_eval
      -- h_eval: 0 = y i
      -- Need: 0 = y i, but h_eval gives 0 = y i, so exact h_eval
      exact h_eval
    · rw [if_neg hi_y] at h_eval
      -- h_eval: 0 = 0
      have hy0 : y i = 0 := by
        contrapose! hi_y
        rw [Finsupp.mem_support_iff]
        exact hi_y
      rw [hy0]