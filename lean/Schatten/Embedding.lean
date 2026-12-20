import Schatten.Basic

/-! # The linear embedding and its dimension -/

noncomputable section
namespace Schatten

variable {D K : Type} [Fintype D] [Fintype K]

/-- Apply the graph embedding of the assigned orthogonal map to each row. -/
def embed (G : Family D K) (g : Bool × K → D) :
    ((Bool × K) × K → ℝ) →ₗ[ℝ] Matrix (Bool × K) (Bool × K) ℝ where
  toFun := graph G g
  map_add' x y := by
    ext i j
    rcases j with ⟨b, k⟩
    cases b
    · rfl
    · exact congrFun (map_add (G.Q (g i)) (fun t => x (i, t)) (fun t => y (i, t))) k
  map_smul' a x := by
    ext i j
    rcases j with ⟨b, k⟩
    cases b
    · rfl
    · exact congrFun (map_smul (G.Q (g i)) a (fun t => x (i, t))) k

theorem embed_injective (G : Family D K) (g : Bool × K → D) :
    Function.Injective (embed G g) := by
  intro x y h
  funext p
  rcases p with ⟨i, k⟩
  exact congrArg (fun Z : Matrix (Bool × K) (Bool × K) ℝ => Z i (false, k)) h

theorem embed_dimension (G : Family D K) (g : Bool × K → D) :
    Module.finrank ℝ (LinearMap.range (embed G g)) = Fintype.card ((Bool × K) × K) := by
  rw [LinearMap.finrank_range_of_inj (embed_injective G g), Module.finrank_pi]

end Schatten
