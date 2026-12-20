import Schatten.LowerAux
import Schatten.Mass
import Schatten.Row
import Schatten.Group
import Schatten.Spectral

noncomputable section
open scoped BigOperators Matrix

namespace Schatten

/-- The inverse estimate for the graph embedding. Each row is controlled
by the weight of its label, and the total weight is bounded by Bessel. -/
theorem graph_lower (d : ℕ) (G : Family (Fin d) (Slots d)) (x : Coeff d → ℝ) :
    ell x ≤ Real.sqrt (Fintype.card (Slots d) : ℝ) *
      Real.sqrt ((2 : ℝ)^d * Real.sqrt d) * traceNorm (graph G grp x) := by
  obtain ⟨A, B, h, hA, hB⟩ := balanced (graph G grp x)
  have hs := group_bound d G B (mass_bound G B)
  rw [hB] at hs
  exact lower_of_row_weights x A (fun i => Real.sqrt (mass B G.Q (grp i)))
    ((2 : ℝ)^d * Real.sqrt d) (traceNorm (graph G grp x))
    (by positivity) (traceNorm_nonneg _) hA (fun _ => Real.sqrt_nonneg _) hs
    (row_bound G grp x A B h)

end Schatten
