import Mathlib
import Schatten.Contraction

/-!
# Norm axioms for the spectral trace norm

The balanced factorization and the bound on the trace pairing show that
each spectral witness gives a supporting linear functional.  This yields
the triangle inequality directly, including for singular matrices.
-/

namespace Schatten

open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Any witness of the indicated form is bounded above by the trace norm. -/
theorem witness_le_traceNorm (X U V : Matrix I I ℝ) (d : I → ℝ)
    (hV : V * Vᵀ = 1) (hU : Uᵀ * U = Matrix.diagonal d) (hd : ∀ i, d i ≤ 1) :
    Matrix.trace (Uᵀ * X * V) ≤ traceNorm X := by
  obtain ⟨A, B, hAB, hA, hB⟩ := balanced X
  have hp := witness_mul_le A B U V d hV hU hd
  rw [← hAB, hA, hB, Real.mul_self_sqrt (traceNorm_nonneg X)] at hp
  exact hp

@[simp] theorem traceNorm_zero : traceNorm (0 : Matrix I I ℝ) = 0 := by
  obtain ⟨U, V, _, _, _, _, h⟩ := traceNorm_witness (0 : Matrix I I ℝ)
  simpa only [Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero] using h

@[simp] theorem traceNorm_eq_zero_iff (X : Matrix I I ℝ) :
    traceNorm X = 0 ↔ X = 0 := by
  constructor
  · intro h
    obtain ⟨A, B, hAB, hA, _⟩ := balanced X
    rw [h, frobSq] at hA
    have hzero : A = 0 := by
      ext i j
      have hi : (∑ k, A i k ^ 2) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦
          Finset.sum_nonneg (fun k _ ↦ sq_nonneg (A l k)))).mp hA i (Finset.mem_univ _)
      exact sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (A i k))).mp hi j
          (Finset.mem_univ _))
    rw [hAB, hzero, Matrix.zero_mul]
  · rintro rfl
    exact traceNorm_zero

theorem traceNorm_add_le (X Y : Matrix I I ℝ) :
    traceNorm (X + Y) ≤ traceNorm X + traceNorm Y := by
  obtain ⟨U, V, d, hV, hU, hd, h⟩ := traceNorm_witness (X + Y)
  rw [h, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
  exact add_le_add (witness_le_traceNorm X U V d hV hU hd)
    (witness_le_traceNorm Y U V d hV hU hd)

private theorem traceNorm_smul_le (c : ℝ) (X : Matrix I I ℝ) :
    traceNorm (c • X) ≤ |c| * traceNorm X := by
  obtain ⟨A, B, hAB, hA, hB⟩ := balanced X
  have hc : frobSq (c • A) = c ^ 2 * frobSq A := by
    simp only [frobSq, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  have hp := traceNorm_mul_transpose_le (c • A) B
  rw [Matrix.smul_mul, ← hAB, hc, hA, hB, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, mul_assoc, Real.mul_self_sqrt (traceNorm_nonneg X)] at hp
  exact hp

theorem traceNorm_smul (c : ℝ) (X : Matrix I I ℝ) :
    traceNorm (c • X) = |c| * traceNorm X := by
  refine le_antisymm (traceNorm_smul_le c X) ?_
  by_cases hc : c = 0
  · simp [hc]
  · have h := traceNorm_smul_le c⁻¹ (c • X)
    rw [inv_smul_smul₀ hc, abs_inv] at h
    exact (le_inv_mul_iff₀ (abs_pos.mpr hc)).mp h

end Schatten
