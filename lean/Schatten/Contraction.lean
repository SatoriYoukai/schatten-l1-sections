import Mathlib
import Schatten.Spectral

/-!
# Trace norm of a product

Move the spectral witness onto the second factor and use Cauchy–Schwarz
on the entries. The diagonal Gram matrix of the witness also covers the
zero singular values, without any invertibility assumption.
-/

namespace Schatten

open scoped Matrix

variable {I : Type} [Fintype I]

private theorem frobSq_row_gram (X : Matrix I I ℝ) :
    frobSq X = Matrix.trace (X * Xᵀ) := by
  simp only [frobSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, pow_two]

private theorem frobSq_left_gram (U X : Matrix I I ℝ) :
    frobSq (U * X) = Matrix.trace ((Uᵀ * U) * (X * Xᵀ)) := by
  rw [frobSq_row_gram, Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

private theorem frobSq_left_contraction [DecidableEq I] (U X : Matrix I I ℝ) (d : I → ℝ)
    (hU : Uᵀ * U = Matrix.diagonal d) (hd : ∀ i, d i ≤ 1) :
    frobSq (U * X) ≤ frobSq X := by
  rw [frobSq_left_gram, hU, frobSq_row_gram]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_left ?_ (hd i)
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private theorem trace_pairing_le (A C : Matrix I I ℝ) :
    Matrix.trace (A * Cᵀ) ≤ Real.sqrt (frobSq A) * Real.sqrt (frobSq C) := by
  simpa only [frobSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Fintype.sum_prod_type] using
    Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (I × I))
      (fun p ↦ A p.1 p.2) (fun p ↦ C p.1 p.2)

/-- Bound the trace pairing with any witness of the spectral form. -/
theorem witness_mul_le [DecidableEq I] (A B U V : Matrix I I ℝ) (d : I → ℝ)
    (hV : V * Vᵀ = 1) (hU : Uᵀ * U = Matrix.diagonal d) (hd : ∀ i, d i ≤ 1) :
    Matrix.trace (Uᵀ * (A * Bᵀ) * V) ≤ Real.sqrt (frobSq A) * Real.sqrt (frobSq B) := by
  have hVB : frobSq (Vᵀ * B) = frobSq B := by
    rw [frobSq_left_gram, Matrix.transpose_transpose, hV, Matrix.one_mul,
      ← frobSq_row_gram]
  calc
    Matrix.trace (Uᵀ * (A * Bᵀ) * V) = Matrix.trace (A * (U * (Vᵀ * B))ᵀ) := by
      rw [Matrix.mul_assoc Uᵀ, Matrix.trace_mul_comm Uᵀ]
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ ≤ Real.sqrt (frobSq A) * Real.sqrt (frobSq (U * (Vᵀ * B))) :=
      trace_pairing_le A _
    _ ≤ Real.sqrt (frobSq A) * Real.sqrt (frobSq B) :=
      mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt ((frobSq_left_contraction U (Vᵀ * B) d hU hd).trans_eq hVB))
        (Real.sqrt_nonneg _)

/-- The trace norm of a product is bounded by the product of the Frobenius norms. -/
theorem traceNorm_mul_transpose_le [DecidableEq I] (A B : Matrix I I ℝ) :
    traceNorm (A * Bᵀ) ≤ Real.sqrt (frobSq A) * Real.sqrt (frobSq B) := by
  obtain ⟨U, V, d, hV, hU, hd, hw⟩ := traceNorm_witness (A * Bᵀ)
  rw [hw]
  exact witness_mul_le A B U V d hV hU hd

end Schatten
