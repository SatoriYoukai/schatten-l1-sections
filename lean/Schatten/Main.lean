import Schatten.Clifford
import Schatten.Distance
import Schatten.Embedding
import Schatten.Lower
import Schatten.Parameters
import Schatten.Upper

/-!
# Counterexamples to Conjecture 72

For each positive d the ambient matrix size is 2 d 2^d. The subspace
has half the dimension of the real matrix space. We use integer
dimension equalities and an arbitrary positive candidate lower bound.
-/

noncomputable section
namespace Schatten

/-- The real subspace used in the construction. -/
def sectionSpace (d : ℕ) : Submodule ℝ (Matrix (Idx d) (Idx d) ℝ) :=
  LinearMap.range (embed (clifford d) grp)

/-- Dimension and distortion, including the numerical constant. -/
theorem explicit_section (d : ℕ) (hd : 0 < d) :
    Module.finrank ℝ (sectionSpace d) = Fintype.card (Coeff d) ∧
    2 * Fintype.card (Coeff d) = Fintype.card (Idx d) ^ 2 ∧
    bm (Coeff d) (sectionSpace d) ≤
      (Fintype.card (Idx d) : ℝ) / (Real.sqrt 2 * Real.sqrt (Real.sqrt d)) := by
  refine ⟨embed_dimension (clifford d) grp, dims d, ?_⟩
  rw [← coefficient d hd]
  exact bm_range_le (embed (clifford d) grp) (embed_injective _ _)
    _ _ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (graph_upper (clifford d) grp) (graph_lower d (clifford d))

/-- For p = 1 and dimension proportion 1/2, every proposed lower
bound c times the matrix size fails at arbitrarily large sizes. -/
theorem counterexample (c : ℝ) (hc : 0 < c) (N : ℕ) :
    ∃ d : ℕ, 0 < d ∧ N < Fintype.card (Idx d) ∧
      ∃ X : Submodule ℝ (Matrix (Idx d) (Idx d) ℝ),
        Module.finrank ℝ X = Fintype.card (Coeff d) ∧
        2 * Fintype.card (Coeff d) = Fintype.card (Idx d) ^ 2 ∧
        bm (Coeff d) X < c * (Fintype.card (Idx d) : ℝ) := by
  obtain ⟨d, hd, hn, hsmall⟩ := small_ratio c hc N
  obtain ⟨hrank, hdim, hbound⟩ := explicit_section d hd
  exact ⟨d, hd, hn, sectionSpace d, hrank, hdim, hbound.trans_lt hsmall⟩

end Schatten
