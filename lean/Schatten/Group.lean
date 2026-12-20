import Schatten.Basic

noncomputable section
open scoped BigOperators Matrix

namespace Schatten

private theorem sum_grp (d : ℕ) (f : Fin d → ℝ) :
    (∑ i : Idx d, f (grp i)) = (2 : ℝ) * 2 ^ d * ∑ j, f j := by
  classical
  simp only [Fintype.sum_prod_type, grp, Finset.sum_const, Fintype.card_bool,
    Finset.card_univ, Fintype.card_pi_const, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Finset.mul_sum]
  ring

theorem group_bound (d : ℕ) (G : Family (Fin d) (Slots d))
    (B : Matrix (Idx d) (Idx d) ℝ)
    (h : ∑ j, mass B G.Q j ≤ (frobSq B / 2) ^ 2) :
    ∑ i : Idx d, Real.sqrt (mass B G.Q (grp i)) ≤
      (2 : ℝ) ^ d * Real.sqrt d * frobSq B := by
  classical
  let f (j : Fin d) := Real.sqrt (mass B G.Q j)
  have hf (j : Fin d) : f j ^ 2 = mass B G.Q j := by
    apply Real.sq_sqrt
    unfold mass
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ frobSq B := by
    unfold frobSq
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hcs : (∑ j, f j) ^ 2 ≤ (d : ℝ) * ∑ j, mass B G.Q j := by
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hf] using
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d => (1 : ℝ)) f
  have hsum : ∑ j, f j ≤ Real.sqrt d * (frobSq B / 2) := by
    have hs := Real.le_sqrt_of_sq_le (hcs.trans (mul_le_mul_of_nonneg_left h hd))
    rwa [Real.sqrt_mul hd, Real.sqrt_sq (div_nonneg hB (by norm_num : (0 : ℝ) ≤ 2))] at hs
  change ∑ i : Idx d, f (grp i) ≤ _
  rw [sum_grp d f]
  calc
    (2 : ℝ) * 2 ^ d * (∑ j, f j)
        ≤ (2 : ℝ) * 2 ^ d * (Real.sqrt d * (frobSq B / 2)) := by
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (2 : ℝ) ^ d * Real.sqrt d * frobSq B := by ring

end Schatten
