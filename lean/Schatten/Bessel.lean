import Schatten.Basic

noncomputable section

open scoped BigOperators

namespace Schatten

private theorem euclidean_inner_coordinates {K : Type} [Fintype K] (x y : K → ℝ) :
    inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ K) (WithLp.toLp 2 y) =
      ∑ k, y k * x k := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]

private theorem euclidean_norm_sq {K : Type} [Fintype K] (x : K → ℝ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℝ K)‖ ^ 2 = sq x :=
  EuclideanSpace.real_norm_sq_eq _

/-- Bessel's inequality for an orthogonal family with the common length of the input. -/
theorem bessel_of_orthogonal {D K : Type} [Fintype D] [Fintype K]
    (Q : D → (K → ℝ) →ₗ[ℝ] (K → ℝ))
    (hi : ∀ j x, sq (Q j x) = sq x)
    (ho : ∀ j l, j ≠ l → ∀ x, ∑ k, Q j x k * Q l x k = 0)
    (u v : K → ℝ) : ∑ j, (∑ k, u k * Q j v k) ^ 2 ≤ sq u * sq v := by
  classical
  by_cases hv0 : sq v = 0
  · have zv : v = 0 := by
      funext k
      have hsum : (∑ t, v t ^ 2) = 0 := hv0
      exact sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun t _ ↦ sq_nonneg (v t))).mp
          hsum k (Finset.mem_univ k))
    rw [hv0, mul_zero]
    simp [zv]
  have hv : 0 ≤ sq v := Finset.sum_nonneg fun k _ ↦ sq_nonneg (v k)
  let r := Real.sqrt (sq v)
  have hr : 0 < r := Real.sqrt_pos.2 (lt_of_le_of_ne hv (Ne.symm hv0))
  have hr_sq : r ^ 2 = sq v := Real.sq_sqrt hv
  let x : EuclideanSpace ℝ K := WithLp.toLp 2 u
  let w (j : D) : EuclideanSpace ℝ K := r⁻¹ • WithLp.toLp 2 (Q j v)
  have hw : Orthonormal ℝ w := by
    refine orthonormal_iff_ite.mpr ?_
    intro j l
    change inner ℝ (r⁻¹ • (WithLp.toLp 2 (Q j v) : EuclideanSpace ℝ K))
      (r⁻¹ • WithLp.toLp 2 (Q l v)) = _
    rw [real_inner_smul_left, real_inner_smul_right]
    by_cases hjl : j = l
    · subst l
      rw [if_pos rfl, real_inner_self_eq_norm_sq, euclidean_norm_sq, hi j v, ← hr_sq]
      calc
        r⁻¹ * (r⁻¹ * r ^ 2) = (r⁻¹ * r) * (r⁻¹ * r) := by ring
        _ = 1 := by simp [inv_mul_cancel₀ hr.ne']
    · rw [if_neg hjl, euclidean_inner_coordinates, ho l j (fun h ↦ hjl h.symm) v, mul_zero, mul_zero]
  have hpair (j : D) : (∑ k, u k * Q j v k) = r * inner ℝ (w j) x := by
    change _ = r * inner ℝ (r⁻¹ • (WithLp.toLp 2 (Q j v) : EuclideanSpace ℝ K))
      (WithLp.toLp 2 u)
    rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul,
      euclidean_inner_coordinates]
  calc
    (∑ j, (∑ k, u k * Q j v k) ^ 2) = (∑ j, ‖inner ℝ (w j) x‖ ^ 2) * r ^ 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hpair j, Real.norm_eq_abs, sq_abs, mul_pow]
      exact mul_comm _ _
    _ ≤ ‖x‖ ^ 2 * r ^ 2 :=
      mul_le_mul_of_nonneg_right (hw.sum_inner_products_le x) (sq_nonneg r)
    _ = sq u * sq v := by
      change ‖(WithLp.toLp 2 u : EuclideanSpace ℝ K)‖ ^ 2 * r ^ 2 = _
      rw [euclidean_norm_sq, hr_sq]

end Schatten
