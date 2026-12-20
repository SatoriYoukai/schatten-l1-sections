import Schatten.Basic

noncomputable section
open scoped BigOperators Matrix

namespace Schatten

private theorem rankOne_cs {I : Type} [Fintype I] (a : I → ℝ) (c : I → I → ℝ) :
    (∑ r, ∑ s, a r * a s * c r s) ≤ sq a * Real.sqrt (∑ r, ∑ s, c r s ^ 2) := by
  have hs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun p : I × I => a p.1 * a p.2) (fun p => c p.1 p.2)
  simp only [Fintype.sum_prod_type] at hs
  have hh : (∑ r, ∑ s, (a r * a s) ^ 2) = sq a ^ 2 := by
    unfold sq
    rw [pow_two (∑ r, a r ^ 2)]
    simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  have ha : 0 ≤ sq a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hh, Real.sqrt_sq ha] at hs
  exact hs

/-- Pair the two blocks of a row using the isometry, then apply Cauchy–Schwarz
to the outer product of the corresponding row of the left factor. -/
theorem row_bound {D K : Type} [Fintype D] [Fintype K] (G : Family D K)
    (g : Bool × K → D) (x : (Bool × K) × K → ℝ)
    (A B : Matrix (Bool × K) (Bool × K) ℝ) (h : graph G g x = A * Bᵀ)
    (i : Bool × K) :
    sq (fun t => x (i,t)) ≤ sq (A i) * Real.sqrt (mass B G.Q (g i)) := by
  let v : K → ℝ := fun t => x (i,t)
  let u : Bool → Bool × K → K → ℝ := fun b r t => B (b,t) r
  have h₀ : v = ∑ s, A i s • u false s := by
    funext t
    change graph G g x i (false,t) = _
    rw [h]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, u]
  have h₁ : G.Q (g i) v = ∑ r, A i r • u true r := by
    funext t
    change graph G g x i (true,t) = _
    rw [h]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, u]
  calc
    sq v = (G.Q (g i) v) ⬝ᵥ (G.Q (g i) v) := by
      rw [← G.isom (g i) v]
      simp only [sq, pow_two, dotProduct]
    _ = (∑ r, A i r • u true r) ⬝ᵥ
        (∑ s, A i s • G.Q (g i) (u false s)) := by
      conv_lhs => lhs; rw [h₁]
      rw [h₀, map_sum]
      simp only [map_smul]
    _ = ∑ r, ∑ s, A i r * A i s * cross B G.Q (g i) r s := by
      rw [sum_dotProduct]
      simp_rw [dotProduct_sum]
      simp_rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, mul_assoc]
      rfl
    _ ≤ _ := rankOne_cs (A i) (cross B G.Q (g i))

end Schatten
