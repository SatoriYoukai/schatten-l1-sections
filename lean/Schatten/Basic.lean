import Mathlib

noncomputable section
open scoped BigOperators Matrix

namespace Schatten

variable {I K D : Type} [Fintype I] [Fintype K] [Fintype D]

def frobSq (A : Matrix I I ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

def ell (x : I → ℝ) : ℝ := ∑ i, |x i|

def sq (x : I → ℝ) : ℝ := ∑ i, x i ^ 2

def cross (B : Matrix (Bool × K) (Bool × K) ℝ)
    (Q : D → (K → ℝ) →ₗ[ℝ] (K → ℝ)) (j : D) (h l : Bool × K) : ℝ :=
  ∑ k, B (true, k) h * (Q j (fun t => B (false, t) l)) k

def mass (B : Matrix (Bool × K) (Bool × K) ℝ)
    (Q : D → (K → ℝ) →ₗ[ℝ] (K → ℝ)) (j : D) : ℝ :=
  ∑ h, ∑ l, cross B Q j h l ^ 2

structure Family (D K : Type) [Fintype D] [Fintype K] where
  Q : D → (K → ℝ) →ₗ[ℝ] (K → ℝ)
  isom : ∀ j x, sq (Q j x) = sq x
  bessel : ∀ (u v : K → ℝ), ∑ j, (∑ k, u k * (Q j v) k) ^ 2 ≤ sq u * sq v

def graph (G : Family D K) (g : Bool × K → D)
    (x : (Bool × K) × K → ℝ) : Matrix (Bool × K) (Bool × K) ℝ :=
  Matrix.of fun i a => if a.1 then G.Q (g i) (fun t => x (i,t)) a.2 else x (i,a.2)

abbrev Bits (d : ℕ) := Fin d → Bool
abbrev Slots (d : ℕ) := Fin d × Bits d
abbrev Idx (d : ℕ) := Bool × Slots d
abbrev Coeff (d : ℕ) := Idx d × Slots d

def grp {d : ℕ} (i : Idx d) : Fin d := i.2.1

end Schatten
