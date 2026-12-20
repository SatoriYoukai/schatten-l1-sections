import Mathlib

/-!
# The Schatten one-norm of real square matrices

The summands are the nonnegative square roots of the eigenvalues of the
Gram matrix.  The index runs over the whole orthonormal eigenbasis, so each
eigenvalue is included with its multiplicity.
-/

namespace Schatten

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The sum of the singular values. Over ℝ, conjugate transpose is transpose. -/
noncomputable def traceNorm (Y : Matrix I I ℝ) : ℝ :=
  ∑ i, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self Y).eigenvalues i)

theorem traceNorm_nonneg (Y : Matrix I I ℝ) : 0 ≤ traceNorm Y :=
  Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

end Schatten
