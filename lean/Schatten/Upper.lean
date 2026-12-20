import Schatten.Basic
import Schatten.Contraction

noncomputable section
open scoped BigOperators Matrix

namespace Schatten

/-- Split each row length equally between the diagonal and the scaled rows.
The zero rows contribute zero to both Frobenius norms. -/
theorem traceNorm_le_sum_row_length {I : Type} [Fintype I] [DecidableEq I]
    (Y : Matrix I I ℝ) :
    traceNorm Y ≤ ∑ i, Real.sqrt (∑ j, Y i j ^ 2) := by
  let r : I → ℝ := fun i => Real.sqrt (∑ j, Y i j ^ 2)
  have hr (i : I) : 0 ≤ r i := Real.sqrt_nonneg _
  have hr2 (i : I) : r i ^ 2 = ∑ j, Y i j ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  let A : Matrix I I ℝ := Matrix.diagonal fun i => Real.sqrt (r i)
  let B : Matrix I I ℝ := Matrix.of fun j i => Y i j / Real.sqrt (r i)
  have hAB : A * Bᵀ = Y := by
    ext i j
    simp only [A, B, Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : r i = 0
    · have hj : Y i j ^ 2 ≤ ∑ k, Y i k ^ 2 :=
        Finset.single_le_sum (f := fun k => Y i k ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      rw [← hr2 i, h] at hj
      have hz : Y i j = 0 := by nlinarith
      simp [hz]
    · exact mul_div_cancel₀ _ (Real.sqrt_pos.2 (lt_of_le_of_ne (hr i) (Ne.symm h))).ne'
  have hA : frobSq A = ∑ i, r i := by
    unfold frobSq
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · exact (congrArg (fun t : ℝ => t ^ 2)
        (Matrix.diagonal_apply_eq (fun k => Real.sqrt (r k)) i)).trans (Real.sq_sqrt (hr i))
    · intro j _ hji
      simp [A, Matrix.diagonal_apply_ne _ (Ne.symm hji)]
    · simp
  have hB : frobSq B = ∑ i, r i := by
    unfold frobSq
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [B, Matrix.of_apply, div_pow, ← Finset.sum_div, Real.sq_sqrt (hr i)]
    rw [← hr2 i]
    by_cases h : r i = 0
    · simp [h]
    · rw [pow_two, mul_div_cancel_right₀ _ h]
  have h := traceNorm_mul_transpose_le A B
  rw [hAB, hA, hB, Real.mul_self_sqrt (Finset.sum_nonneg fun i _ => hr i)] at h
  exact h

/-- The two blocks of every graph row have the same Euclidean length. -/
theorem graph_upper {D K : Type} [Fintype D] [Fintype K] [DecidableEq K]
    (G : Family D K) (g : Bool × K → D) (x : (Bool × K) × K → ℝ) :
    traceNorm (graph G g x) ≤ Real.sqrt 2 * ell x := by
  refine (traceNorm_le_sum_row_length _).trans ?_
  rw [ell, Fintype.sum_prod_type (fun p => |x p|), Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  let v : K → ℝ := fun k => x (i,k)
  have hv : (∑ j, graph G g x i j ^ 2) = 2 * sq v := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    change sq (G.Q (g i) v) + sq v = _
    rw [G.isom, two_mul]
  rw [hv, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_iff.mpr
  refine ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
  simpa only [sq, sq_abs] using
    (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ) (f := fun k => |v k|)
      (fun _ _ => abs_nonneg _))

end Schatten
