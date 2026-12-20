import Schatten.Basic
import Schatten.Trace

/-!
# Banach–Mazur distance from a real ℓ₁ space to a trace-class subspace

Both operator norms are taken on the respective closed unit balls. We use
the given functions explicitly to avoid ambient norm instances on matrices
or on functions. The infimum ranges over all real linear equivalences.
-/

noncomputable section
namespace Schatten

variable {I C : Type} [Fintype I] [DecidableEq I] [Fintype C]
    {X : Submodule ℝ (Matrix I I ℝ)}

/-- The ℓ₁ to trace-class operator norm. -/
def toTraceNorm (e : (C → ℝ) ≃ₗ[ℝ] X) : ℝ :=
  sSup ((fun x => traceNorm (e x).val) '' {x | ell x ≤ 1})

/-- The trace-class to ℓ₁ operator norm of the inverse. -/
def fromTraceNorm (e : (C → ℝ) ≃ₗ[ℝ] X) : ℝ :=
  sSup ((fun y => ell (e.symm y)) '' {y : X | traceNorm y.val ≤ 1})

/-- Banach–Mazur distance, used for subspaces of dimension `Fintype.card C`. -/
def bm (C : Type) [Fintype C] {I : Type} [Fintype I] [DecidableEq I]
    (X : Submodule ℝ (Matrix I I ℝ)) : ℝ :=
  ⨅ e : (C → ℝ) ≃ₗ[ℝ] X, toTraceNorm e * fromTraceNorm e

theorem toTraceNorm_nonneg (e : (C → ℝ) ≃ₗ[ℝ] X) : 0 ≤ toTraceNorm e := by
  apply Real.sSup_nonneg
  rintro _ ⟨x, _, rfl⟩
  exact traceNorm_nonneg _

theorem fromTraceNorm_nonneg (e : (C → ℝ) ≃ₗ[ℝ] X) : 0 ≤ fromTraceNorm e := by
  apply Real.sSup_nonneg
  rintro _ ⟨y, _, rfl⟩
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem bm_le (e : (C → ℝ) ≃ₗ[ℝ] X) : bm C X ≤ toTraceNorm e * fromTraceNorm e := by
  unfold bm
  refine ciInf_le ?_ e
  refine ⟨0, ?_⟩
  rintro _ ⟨f, rfl⟩
  exact mul_nonneg (toTraceNorm_nonneg f) (fromTraceNorm_nonneg f)

/-- A two-sided estimate for an injection bounds the distance to its range. -/
theorem bm_range_le (T : (C → ℝ) →ₗ[ℝ] Matrix I I ℝ) (hi : Function.Injective T)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : ∀ x, traceNorm (T x) ≤ a * ell x)
    (hl : ∀ x, ell x ≤ b * traceNorm (T x)) :
    bm C (LinearMap.range T) ≤ a * b := by
  let e := LinearEquiv.ofInjective T hi
  have h₁ : toTraceNorm e ≤ a := by
    refine Real.sSup_le ?_ ha
    rintro _ ⟨x, hx, rfl⟩
    exact (hu x).trans (mul_le_of_le_one_right ha hx)
  have h₂ : fromTraceNorm e ≤ b := by
    refine Real.sSup_le ?_ hb
    rintro _ ⟨y, hy, rfl⟩
    have he : T (e.symm y) = y.val := LinearEquiv.ofInjective_symm_apply T (h := hi) y
    have h := hl (e.symm y)
    rw [he] at h
    exact h.trans (mul_le_of_le_one_right hb hy)
  exact (bm_le e).trans (mul_le_mul h₁ h₂ (fromTraceNorm_nonneg e) ha)

end Schatten
