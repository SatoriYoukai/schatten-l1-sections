import Schatten.Basic

noncomputable section
open scoped BigOperators Matrix

namespace Schatten

theorem mass_bound {D K : Type} [Fintype D] [Fintype K] (G : Family D K)
    (B : Matrix (Bool × K) (Bool × K) ℝ) :
    ∑ j, mass B G.Q j ≤ (frobSq B / 2)^2 := by
  let energy (b : Bool) : ℝ := ∑ h : Bool × K, sq (fun k => B (b, k) h)
  have sum_rows (b : Bool) :
      (∑ k : K, ∑ h : Bool × K, B (b, k) h ^ 2) = energy b := by
    dsimp only [energy, sq]
    exact Finset.sum_comm
  have split_frob : frobSq B = energy true + energy false := by
    unfold frobSq
    rw [Fintype.sum_prod_type, Fintype.sum_bool, sum_rows true, sum_rows false]
  calc
    (∑ j, mass B G.Q j) = ∑ h, ∑ l, ∑ j, cross B G.Q j h l ^ 2 := by
      unfold mass
      exact (Finset.sum_comm_cycle (f := fun (h l : Bool × K) (j : D) =>
        cross B G.Q j h l ^ 2)).symm
    _ ≤ ∑ h : Bool × K, ∑ l : Bool × K,
        sq (fun k => B (true, k) h) * sq (fun k => B (false, k) l) := by
      refine Finset.sum_le_sum (fun h _ => Finset.sum_le_sum (fun l _ => ?_))
      exact G.bessel (fun k => B (true, k) h) (fun k => B (false, k) l)
    _ = energy true * energy false :=
      (Fintype.sum_mul_sum (fun h => sq (fun k => B (true, k) h))
        (fun l => sq (fun k => B (false, k) l))).symm
    _ ≤ (frobSq B / 2)^2 := by
      rw [split_frob]
      nlinarith only [sq_nonneg (energy true - energy false)]

end Schatten
