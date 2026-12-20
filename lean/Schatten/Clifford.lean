import Schatten.Bessel

noncomputable section
open scoped BigOperators

namespace Schatten
namespace SignedFlip

variable {d : ℕ}

/-- Flip a single bit, leaving the first (copy) coordinate fixed. -/
def toggle (j : Fin d) (s : Slots d) : Slots d :=
  (s.1, fun i => if i = j then !(s.2 i) else s.2 i)

theorem toggle_twice (j : Fin d) (s : Slots d) :
    toggle j (toggle j s) = s := by
  apply Prod.ext
  · rfl
  · funext i
    by_cases hi : i = j <;> simp [toggle, hi]

theorem toggle_comm (j k : Fin d) (s : Slots d) :
    toggle j (toggle k s) = toggle k (toggle j s) := by
  apply Prod.ext
  · rfl
  · funext i
    simp only [toggle]
    split_ifs <;> rfl

theorem sum_toggle (j : Fin d) (f : Slots d → ℝ) :
    ∑ s, f (toggle j s) = ∑ s, f s :=
  Equiv.sum_comp (Function.Involutive.toPerm (toggle j) (toggle_twice j)) f

def bitSign (b : Bool) : ℝ := if b then -1 else 1

def weight (j : Fin d) (s : Slots d) : ℝ :=
  ∏ i ∈ Finset.Iio j, bitSign (s.2 i)

theorem weight_sq (j : Fin d) (s : Slots d) : weight j s ^ 2 = 1 := by
  unfold weight
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one ?_
  intro i _
  cases s.2 i <;> norm_num [bitSign]

/-- Only flips strictly preceding the signed coordinate reverse its sign. -/
theorem weight_toggle (j k : Fin d) (s : Slots d) :
    weight j (toggle k s) = (if k < j then (-1 : ℝ) else 1) * weight j s := by
  calc
    _ = ∏ i ∈ Finset.Iio j, ((if i = k then (-1 : ℝ) else 1) * bitSign (s.2 i)) := by
      refine Finset.prod_congr rfl ?_
      intro i _
      by_cases hi : i = k
      · simp only [toggle, if_pos hi]
        cases s.2 i <;> norm_num [bitSign]
      · simp [toggle, hi]
    _ = _ := by
      simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq' _ k (fun _ => (-1 : ℝ)),
        Finset.mem_Iio, weight]

def act (j : Fin d) : (Slots d → ℝ) →ₗ[ℝ] (Slots d → ℝ) where
  toFun x s := weight j s * x (toggle j s)
  map_add' x y := by
    funext s
    exact mul_add _ _ _
  map_smul' a x := by
    funext s
    change weight j s * (a * x (toggle j s)) = a * (weight j s * x (toggle j s))
    exact mul_left_comm _ _ _

theorem act_apply (j : Fin d) (x : Slots d → ℝ) (s : Slots d) :
    act j x s = weight j s * x (toggle j s) := rfl

theorem act_isom (j : Fin d) (x : Slots d → ℝ) : sq (act j x) = sq x := by
  simp only [sq, act_apply, mul_pow, weight_sq, one_mul]
  exact sum_toggle j (fun s => x s ^ 2)

/-- Reindex the inner product by each of the two flips. The two summands
at every word have opposite signs and the same pair of vector entries. -/
theorem act_orthogonal_lt {j k : Fin d} (h : j < k) (x : Slots d → ℝ) :
    ∑ s, act j x s * act k x s = 0 := by
  let f : Slots d → ℝ := fun s => act j x s * act k x s
  have hc : ∑ s, f (toggle j s) = - ∑ s, f (toggle k s) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro s _
    simp only [f, act_apply, toggle_twice, weight_toggle, lt_irrefl,
      h, not_lt_of_ge h.le, if_false, if_true]
    rw [toggle_comm k j s]
    ring
  rw [sum_toggle j f, sum_toggle k f] at hc
  change ∑ s, f s = 0
  linarith only [hc]

theorem act_orthogonal (j k : Fin d) (hne : j ≠ k) (x : Slots d → ℝ) :
    ∑ s, act j x s * act k x s = 0 := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact act_orthogonal_lt h x
  · simpa only [mul_comm] using act_orthogonal_lt h x

end SignedFlip

/-- The signed bit flips on d copies of the Boolean cube. -/
def clifford (d : ℕ) : Family (Fin d) (Slots d) where
  Q := SignedFlip.act
  isom := SignedFlip.act_isom
  bessel := bessel_of_orthogonal SignedFlip.act SignedFlip.act_isom SignedFlip.act_orthogonal

end Schatten
