import Mathlib
import Schatten.Basic
import Schatten.Trace

/-!
# Spectral decompositions used for the trace norm

Choose an orthonormal eigenbasis of the Gram matrix.  The columns of the
rotated matrix are then orthogonal and have lengths equal to the singular
values.  This gives both a balanced factorization and a witness for the
trace pairing.  Zero columns are allowed throughout.
-/

namespace Schatten

open scoped Matrix

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem gram_basis (Y : Matrix I I ℝ) :
    ∃ (V : Matrix I I ℝ) (s : I → ℝ),
      Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧
      (Y * V)ᵀ * (Y * V) = Matrix.diagonal (fun i ↦ s i ^ 2) ∧
      (∀ i, 0 ≤ s i) ∧ traceNorm Y = ∑ i, s i := by
  let h := Matrix.isHermitian_conjTranspose_mul_self Y
  let V : Matrix I I ℝ := h.eigenvectorUnitary
  refine ⟨V, fun i ↦ Real.sqrt (h.eigenvalues i), ?_, ?_, ?_,
    fun _ ↦ Real.sqrt_nonneg _, rfl⟩
  · have hV : star V * V = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hV
  · have hV : V * star V = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using hV
  · have he := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at he
    change star V * (Yᴴ * Y) * V = Matrix.diagonal h.eigenvalues at he
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at he
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Yᵀ, ← Matrix.mul_assoc, he]
    apply congrArg Matrix.diagonal
    funext i
    exact (Real.sq_sqrt (Matrix.eigenvalues_conjTranspose_mul_self_nonneg Y i)).symm

omit [DecidableEq I] in
private theorem column_sq (C : Matrix I I ℝ) (j : I) :
    (∑ i, C i j ^ 2) = (Cᵀ * C) j j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, pow_two]

private theorem scaled_frobSq (C : Matrix I I ℝ) (d : I → ℝ) :
    frobSq (C * Matrix.diagonal d) = ∑ j, (Cᵀ * C) j j * d j ^ 2 := by
  unfold frobSq
  rw [Finset.sum_comm]
  simp only [Matrix.mul_diagonal, mul_pow, ← Finset.sum_mul, column_sq]

/-- Both factors have squared Frobenius norm equal to the trace norm.
The construction divides the rotated columns by the square roots of
their lengths. A column of length zero is proved to vanish separately. -/
theorem balanced (Y : Matrix I I ℝ) :
    ∃ A B : Matrix I I ℝ, Y = A * Bᵀ ∧ frobSq A = traceNorm Y ∧
      frobSq B = traceNorm Y := by
  obtain ⟨V, s, hV, hV', hgram, hs, hsum⟩ := gram_basis Y
  let C := Y * V
  let t : I → ℝ := fun j ↦ Real.sqrt (s j)
  let u : I → ℝ := fun j ↦ (t j)⁻¹
  have ht (j : I) : t j ^ 2 = s j := Real.sq_sqrt (hs j)
  change Cᵀ * C = _ at hgram
  have hrec : C * Matrix.diagonal u * Matrix.diagonal t = C := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.mul_diagonal]
    by_cases hz : t j = 0
    · have hs0 : s j = 0 := by rw [← ht j, hz, pow_two, zero_mul]
      have hcol : (∑ k, C k j ^ 2) = 0 := by
        rw [column_sq, hgram, Matrix.diagonal_apply_eq, hs0, pow_two, zero_mul]
      have hij : C i j ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg (C k j))).mp hcol i
          (Finset.mem_univ _)
      simp only [sq_eq_zero_iff.mp hij, zero_mul]
    · change C i j * (t j)⁻¹ * t j = C i j
      rw [mul_assoc, inv_mul_cancel₀ hz, mul_one]
  refine ⟨C * Matrix.diagonal u, V * Matrix.diagonal t, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.diagonal_transpose, ← Matrix.mul_assoc, hrec]
    change Y = Y * V * Vᵀ
    rw [Matrix.mul_assoc, hV', Matrix.mul_one]
  · rw [scaled_frobSq, hgram, hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diagonal_apply_eq]
    change s i ^ 2 * ((t i)⁻¹) ^ 2 = s i
    rw [inv_pow, ht, pow_two, mul_self_mul_inv]
  · rw [scaled_frobSq, hV, hsum]
    simp only [Matrix.one_apply_eq, one_mul, ht]

/-- A trace-pairing witness with orthogonal right factor and a left
factor whose columns are either orthonormal or zero. -/
theorem traceNorm_witness (Y : Matrix I I ℝ) :
    ∃ (U V : Matrix I I ℝ) (d : I → ℝ), V * Vᵀ = 1 ∧
      Uᵀ * U = Matrix.diagonal d ∧ (∀ i, d i ≤ 1) ∧
      traceNorm Y = Matrix.trace (Uᵀ * Y * V) := by
  obtain ⟨V, s, _, hV, hgram, _, hsum⟩ := gram_basis Y
  let u : I → ℝ := fun i ↦ (s i)⁻¹
  let U := Y * V * Matrix.diagonal u
  have hcross : Uᵀ * (Y * V) = Matrix.diagonal s := by
    change (Y * V * Matrix.diagonal u)ᵀ * (Y * V) = Matrix.diagonal s
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc, hgram,
      Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext i
    change (s i)⁻¹ * s i ^ 2 = s i
    rw [pow_two, ← mul_assoc, inv_mul_mul_self]
  refine ⟨U, V, fun i ↦ s i * u i, hV, ?_, ?_, ?_⟩
  · change Uᵀ * (Y * V * Matrix.diagonal u) = _
    rw [← Matrix.mul_assoc, hcross, Matrix.diagonal_mul_diagonal]
  · intro i
    change s i * (s i)⁻¹ ≤ 1
    by_cases hi : s i = 0
    · simp [hi]
    · rw [mul_inv_cancel₀ hi]
  · rw [Matrix.mul_assoc, hcross, Matrix.trace_diagonal, hsum]

end Schatten
