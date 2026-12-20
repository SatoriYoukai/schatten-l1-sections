import Schatten.Basic

noncomputable section
open scoped BigOperators Matrix

namespace Schatten

variable {I K : Type} [Fintype I] [Fintype K]

private theorem row_ell_le (z : K → ℝ) :
    ell z ≤ Real.sqrt (Fintype.card K : ℝ) * Real.sqrt (sq z) := by
  simpa [ell, sq] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : K => (1 : ℝ)) (fun k => |z k|)

/-- Cauchy--Schwarz within each row and then over rows, with the two
factor energies normalized to the same nonnegative number T. -/
theorem lower_of_row_weights (x : I × K → ℝ) (A : Matrix I I ℝ)
    (w : I → ℝ) (r T : ℝ) (hr : 0 ≤ r) (hT : 0 ≤ T)
    (hA : frobSq A = T) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ r * T)
    (hx : ∀ i, sq (fun t => x (i,t)) ≤ sq (A i) * w i) :
    ell x ≤ Real.sqrt (Fintype.card K : ℝ) * Real.sqrt r * T := by
  have ha : ∀ i, 0 ≤ sq (A i) :=
    fun i => Finset.sum_nonneg fun t _ => sq_nonneg (A i t)
  have hsum : ∑ i, sq (A i) = T := hA
  calc
    ell x = ∑ i, ell (fun t => x (i,t)) := Fintype.sum_prod_type _
    _ ≤ ∑ i, Real.sqrt (Fintype.card K : ℝ) *
        (Real.sqrt (sq (A i)) * Real.sqrt (w i)) := by
      refine Finset.sum_le_sum fun i _ => (row_ell_le _).trans ?_
      rw [← Real.sqrt_mul (ha i)]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hx i)) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (Fintype.card K : ℝ) *
        (Real.sqrt (∑ i, sq (A i)) * Real.sqrt (∑ i, w i)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (Real.sum_sqrt_mul_sqrt_le Finset.univ ha hw) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (Fintype.card K : ℝ) *
        (Real.sqrt T * Real.sqrt (r * T)) := by
      rw [hsum]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)
    _ = Real.sqrt (Fintype.card K : ℝ) * Real.sqrt r * T := by
      rw [Real.sqrt_mul hr, mul_left_comm (Real.sqrt T), Real.mul_self_sqrt hT,
        mul_assoc]

end Schatten
