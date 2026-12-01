/-
  ModuleWeyl5.lean

  Standalone scratch module (namespace `HuaModules`), pure Mathlib, no sorry:

  * `cubic_second_diff`     : explicit second difference of `n ↦ n³` over `ℤ`;
  * `geom_phase_add`        : uniform bound for linear-phase geometric sums
    `‖∑_{m<M} e(c m + d)‖ ≤ 2 / ‖e(c) - 1‖`;
  * `norm_sum_exp_int_le`   : the `d = 0` specialization for downstream use.

  `ModuleWeyl2.lean` is *not* imported (no built olean); its helpers (`E`, `E_pow`,
  `geom_sum_norm_le`, …) are restated and reproved here.
-/
import Mathlib

namespace HuaModules

/-- The additive character `t ↦ e^{2πit}`. -/
noncomputable def E (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

/-! ## 1. Second difference of the cubic -/

/-- Second difference of the cubic polynomial in the two directions `h`, `k`. -/
theorem cubic_second_diff (m h k : ℤ) :
    (m + h + k) ^ 3 - (m + h) ^ 3 - (m + k) ^ 3 + m ^ 3 = 3 * h * k * (2 * m + h + k) := by
  ring

/-! ## 2. Basic properties of the character -/

/-- The character converts addition into multiplication. -/
theorem E_add (x y : ℝ) : E (x + y) = E x * E y := by
  unfold E
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Powers of the character: `(E t) ^ n = E (t * n)`. -/
theorem E_pow (t : ℝ) (n : ℕ) : (E t) ^ n = E (t * n) := by
  unfold E
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The character has norm one. -/
theorem E_norm (t : ℝ) : ‖E t‖ = 1 := by
  unfold E
  rw [Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)).re = 0 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)
          = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [hre, Real.exp_zero]

/-! ## 3. Geometric-series bound and linear-phase refinement -/

/-- **Geometric-series bound.**  If `E t ≠ 1`, the partial sums of `n ↦ e(t n)`
are bounded by `2 / ‖E t - 1‖`, uniformly in `N` (valid for `N = 0` too, since
`geom_sum_mul` holds at `N = 0`). -/
theorem geom_sum_norm_le (t : ℝ) (N : ℕ) (ht : E t ≠ 1) :
    ‖∑ n ∈ Finset.range N, E (t * n)‖ ≤ 2 / ‖E t - 1‖ := by
  rw [Finset.sum_congr rfl (fun n _ => (E_pow t n).symm)]
  have hden : 0 < ‖E t - 1‖ := by
    rw [norm_pos_iff]
    exact sub_ne_zero.mpr ht
  rw [le_div_iff₀ hden]
  have hprod : ‖∑ n ∈ Finset.range N, (E t) ^ n‖ * ‖E t - 1‖ = ‖(E t) ^ N - 1‖ := by
    rw [← norm_mul, geom_sum_mul (E t) N]
  rw [hprod]
  calc ‖(E t) ^ N - 1‖ ≤ ‖(E t) ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by
        rw [norm_pow, E_norm, one_pow, norm_one]
        norm_num

/-- **Linear-phase geometric sum.**  Multiplying the geometric progression by the
constant phase `E d` (of norm one) leaves the bound unchanged:
`‖∑_{m<M} e(c m + d)‖ ≤ 2 / ‖E c - 1‖`, uniformly in `M` and `d`. -/
theorem geom_phase_add (c d : ℝ) (M : ℕ) (hc : E c ≠ 1) :
    ‖∑ m ∈ Finset.range M, E (c * m + d)‖ ≤ 2 / ‖E c - 1‖ := by
  have hsum : ∑ m ∈ Finset.range M, E (c * m + d)
      = (∑ m ∈ Finset.range M, E (c * m)) * E d := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun m _ => E_add (c * m) d)
  rw [hsum, norm_mul, E_norm, mul_one]
  exact geom_sum_norm_le c M hc

/-- **Specialization `d = 0`** of `geom_phase_add`, with the cast written
explicitly, for downstream consumers. -/
theorem norm_sum_exp_int_le (c : ℝ) (hc : E c ≠ 1) (M : ℕ) :
    ‖∑ m ∈ Finset.range M, E (c * (m : ℝ))‖ ≤ 2 / ‖E c - 1‖ :=
  geom_sum_norm_le c M hc

end HuaModules
