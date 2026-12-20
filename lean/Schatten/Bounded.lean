import Schatten.Distance

/-!
# The real suprema and infimum in the distance formula

Given one embedding with two-sided estimates, every linear equivalence onto
its range has bounded images of both unit balls. Change coordinates on the
ℓ₁ side, where finite-dimensional continuity is available. Thus the real
suprema and infimum in `bm` have their order-theoretic universal properties.
-/

noncomputable section
namespace Schatten

variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C]

private theorem ell_ball_bound (f : (C → ℝ) ≃ₗ[ℝ] (C → ℝ)) (r : ℝ) (hr : 0 ≤ r) :
    ∃ K : ℝ, ∀ x, ell x ≤ r → ell (f x) ≤ K := by
  let g := LinearMap.toContinuousLinearMap f.toLinearMap
  refine ⟨∑ _i : C, ‖g‖ * r, ?_⟩
  intro x hx
  have hxr : ‖x‖ ≤ r := by
    refine (pi_norm_le_iff_of_nonneg hr).2 fun i => ?_
    rw [Real.norm_eq_abs]
    exact le_trans (Finset.single_le_sum (f := fun j => |x j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)) hx
  unfold ell
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (g x) i).trans
    ((g.le_opNorm x).trans (mul_le_mul_of_nonneg_left hxr (norm_nonneg _)))

/-- Both unit-ball suprema are genuine least upper bounds for every
equivalence with the given range, and the distance is a greatest lower bound. -/
theorem bm_range_extrema (T : (C → ℝ) →ₗ[ℝ] Matrix I I ℝ) (hi : Function.Injective T)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : ∀ x, traceNorm (T x) ≤ a * ell x)
    (hl : ∀ x, ell x ≤ b * traceNorm (T x)) :
    (∀ e : (C → ℝ) ≃ₗ[ℝ] LinearMap.range T,
      IsLUB ((fun x => traceNorm (e x).val) '' {x | ell x ≤ 1}) (toTraceNorm e) ∧
      IsLUB ((fun y => ell (e.symm y)) ''
        {y : LinearMap.range T | traceNorm y.val ≤ 1}) (fromTraceNorm e)) ∧
    IsGLB (Set.range fun e : (C → ℝ) ≃ₗ[ℝ] LinearMap.range T =>
      toTraceNorm e * fromTraceNorm e) (bm C (LinearMap.range T)) := by
  let e₀ := LinearEquiv.ofInjective T hi
  have he₀ (y : LinearMap.range T) : T (e₀.symm y) = y.val :=
    LinearEquiv.ofInjective_symm_apply T (h := hi) y
  constructor
  · intro e
    constructor
    · refine isLUB_csSup ?_ ?_
      · exact ⟨_, 0, show ell (0 : C → ℝ) ≤ 1 by simp [ell], rfl⟩
      obtain ⟨K, hK⟩ := ell_ball_bound (e.trans e₀.symm) 1 zero_le_one
      refine ⟨a * K, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have h := hu (e₀.symm (e x))
      rw [he₀] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hK x hx) ha)
    · refine isLUB_csSup ?_ ?_
      · have hz : traceNorm (e₀ 0).val ≤ 1 := (hu 0).trans (by simp [ell])
        exact ⟨_, e₀ 0, hz, rfl⟩
      obtain ⟨K, hK⟩ := ell_ball_bound (e₀.trans e.symm) b hb
      refine ⟨K, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have h := hl (e₀.symm y)
      rw [he₀] at h
      have hy' := h.trans (mul_le_of_le_one_right hb hy)
      simpa only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] using hK _ hy'
  · let : Nonempty ((C → ℝ) ≃ₗ[ℝ] LinearMap.range T) := ⟨e₀⟩
    refine isGLB_ciInf ⟨0, ?_⟩
    rintro _ ⟨e, rfl⟩
    exact mul_nonneg (toTraceNorm_nonneg e) (fromTraceNorm_nonneg e)

end Schatten
