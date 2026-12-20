import Schatten.Basic

noncomputable section

namespace Schatten

private theorem slots_cardinality (d : ℕ) : Fintype.card (Slots d) = d * 2 ^ d := by
  simp only [Slots, Bits, Fintype.card_prod, Fintype.card_fin, Fintype.card_fun,
    Fintype.card_bool]

private theorem idx_cardinality (d : ℕ) : Fintype.card (Idx d) = 2 * (d * 2 ^ d) := by
  unfold Idx
  rw [Fintype.card_prod, Fintype.card_bool, slots_cardinality]

theorem dims (d : ℕ) : 2 * Fintype.card (Coeff d) = Fintype.card (Idx d) ^ 2 := by
  simp only [Coeff, Idx, Fintype.card_prod, Fintype.card_bool]
  ring

theorem coefficient (d : ℕ) (hd : 0 < d) :
    Real.sqrt 2 * (Real.sqrt (Fintype.card (Slots d) : ℝ) *
      Real.sqrt ((2 : ℝ) ^ d * Real.sqrt d)) =
    (Fintype.card (Idx d) : ℝ) / (Real.sqrt 2 * Real.sqrt (Real.sqrt d)) := by
  rw [slots_cardinality, idx_cardinality]
  push_cast
  have hden : Real.sqrt 2 * Real.sqrt (Real.sqrt d) ≠ 0 := by positivity
  apply (eq_div_iff hden).2
  rw [Real.sqrt_mul (Nat.cast_nonneg d),
    Real.sqrt_mul (show 0 ≤ (2 : ℝ) ^ d by positivity)]
  calc
    _ = Real.sqrt 2 ^ 2 * Real.sqrt d * Real.sqrt ((2 : ℝ) ^ d) ^ 2 *
        Real.sqrt (Real.sqrt d) ^ 2 := by ring
    _ = _ := by
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt (show 0 ≤ (2 : ℝ) ^ d by positivity),
        Real.sq_sqrt (Real.sqrt_nonneg _)]
      rw [show 2 * Real.sqrt d * (2 : ℝ) ^ d * Real.sqrt d =
        2 * (Real.sqrt d ^ 2 * (2 : ℝ) ^ d) by ring, Real.sq_sqrt (Nat.cast_nonneg d)]

theorem small_ratio (c : ℝ) (hc : 0 < c) (N : ℕ) :
    ∃ d : ℕ, 0 < d ∧ N < Fintype.card (Idx d) ∧
      (Fintype.card (Idx d) : ℝ) / (Real.sqrt 2 * Real.sqrt (Real.sqrt d)) <
        c * (Fintype.card (Idx d) : ℝ) := by
  obtain ⟨d, hd⟩ := exists_nat_gt (max (N : ℝ) (((1 / c) ^ 2) ^ 2))
  obtain ⟨hN, hc'⟩ := max_lt_iff.mp hd
  have hNd : N < d := by exact_mod_cast hN
  have hd0 : 0 < d := lt_of_le_of_lt (Nat.zero_le N) hNd
  have hcard : N < Fintype.card (Idx d) := by
    rw [idx_cardinality]
    calc
      N < d := hNd
      _ ≤ d * 2 ^ d := le_mul_of_one_le_right (Nat.zero_le d) (one_le_pow₀ (by decide))
      _ ≤ 2 * (d * 2 ^ d) := le_mul_of_one_le_left (Nat.zero_le _) (by decide)
  refine ⟨d, hd0, hcard, ?_⟩
  have hn : (0 : ℝ) < Fintype.card (Idx d) := by
    exact_mod_cast (lt_of_le_of_lt (Nat.zero_le N) hcard)
  have hroot : 1 / c < Real.sqrt (Real.sqrt d) :=
    Real.lt_sqrt_of_sq_lt (Real.lt_sqrt_of_sq_lt hc')
  have ht : 1 ≤ Real.sqrt 2 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by norm_num : (1 : ℝ) ≤ 2)
  have hden : 1 / c < Real.sqrt 2 * Real.sqrt (Real.sqrt d) :=
    hroot.trans_le (le_mul_of_one_le_left (Real.sqrt_nonneg _) ht)
  have hsmall : 1 / (Real.sqrt 2 * Real.sqrt (Real.sqrt d)) < c := by
    have hpos : 0 < Real.sqrt 2 * Real.sqrt (Real.sqrt d) := by positivity
    apply (div_lt_iff₀ hpos).2
    rw [mul_comm]
    exact (div_lt_iff₀ hc).1 hden
  simpa only [div_mul_eq_mul_div, one_mul] using mul_lt_mul_of_pos_right hsmall hn

end Schatten
