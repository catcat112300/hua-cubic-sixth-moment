import Mathlib

/-!
# ModuleWeyl4：‖E t − 1‖ 的下界（任务 A）与 Dirichlet 逼近形状（任务 B）

任务 A（主）：`norm_E_sub_one_ge : |t| ≤ 1/2 → 4 * |t| ≤ ‖E t - 1‖`。
路线：`‖E t - 1‖ = 2 * |sin(π t)|`（半角恒等式，同 ModuleWeyl2 的 Lipschitz 上界证明），
再用 Mathlib 现成的 **Jordan 不等式** `Real.mul_abs_le_abs_sin : |x| ≤ π/2 → 2/π * |x| ≤ |sin x|`
在 `x = π t` 处取值。

任务 B（摸底）：形状 `∃ q, 1 ≤ q ≤ U, ∃ m : ℤ, |q t - m| ≤ 1/U` 即 Dirichlet 逼近定理。
Mathlib 已有 `Real.exists_int_int_abs_mul_sub_le` / `Real.exists_nat_abs_mul_sub_round_le`
（鸽笼原理证明，`NumberTheory/DiophantineApproximation/Basic.lean`），
本文件末尾顺手把实数 `U ≥ 1` 版本推出来（`exists_nat_abs_mul_sub_le_of_one_le`）。

纯 Mathlib，无 sorry，无 axiom 依赖超出 `[propext, Classical.choice, Quot.sound]`。
-/

namespace HuaModules

/-- 加法特征 `t ↦ e^{2πit}`（与 ModuleWeyl2 同一定义，scratch 目录非 lake 包，故复制）。 -/
noncomputable def E (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

/-- **精确半角恒等式**：`‖E t - 1‖ = 2 |sin(π t)|`。 -/
theorem norm_E_sub_one_eq_two_abs_sin (t : ℝ) :
    ‖E t - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
  have hE : E t = Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
    unfold E
    congr 1
    push_cast
    ring
  have hsub : E t - 1 = ((Real.cos (2 * Real.pi * t) - 1 : ℝ) : ℂ)
      + ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ) * Complex.I := by
    rw [hE, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  have hsq : ‖E t - 1‖ ^ 2 = 2 - 2 * Real.cos (2 * Real.pi * t) := by
    rw [Complex.sq_norm, hsub, Complex.normSq_add_mul_I]
    nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * t)]
  have hcos2 : Real.cos (2 * Real.pi * t) = 2 * Real.cos (Real.pi * t) ^ 2 - 1 := by
    have h : 2 * Real.pi * t = 2 * (Real.pi * t) := by ring
    rw [h, Real.cos_two_mul]
  have hhalf : 2 - 2 * Real.cos (2 * Real.pi * t) = 4 * Real.sin (Real.pi * t) ^ 2 := by
    rw [hcos2]
    nlinarith [Real.sin_sq (Real.pi * t)]
  have hsq' : ‖E t - 1‖ ^ 2 = (2 * Real.sin (Real.pi * t)) ^ 2 := by
    rw [hsq, hhalf]
    ring
  have h2 : (2 * Real.sin (Real.pi * t)) ^ 2 = (2 * |Real.sin (Real.pi * t)|) ^ 2 := by
    have hs : |Real.sin (Real.pi * t)| ^ 2 = Real.sin (Real.pi * t) ^ 2 := sq_abs _
    calc (2 * Real.sin (Real.pi * t)) ^ 2
        = 4 * Real.sin (Real.pi * t) ^ 2 := by ring
      _ = 4 * |Real.sin (Real.pi * t)| ^ 2 := by rw [← hs]
      _ = (2 * |Real.sin (Real.pi * t)|) ^ 2 := by ring
  calc ‖E t - 1‖ = Real.sqrt (‖E t - 1‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg (E t - 1))).symm
    _ = Real.sqrt ((2 * Real.sin (Real.pi * t)) ^ 2) := by rw [hsq']
    _ = Real.sqrt ((2 * |Real.sin (Real.pi * t)|) ^ 2) := by rw [h2]
    _ = 2 * |Real.sin (Real.pi * t)| := Real.sqrt_sq (by positivity)

/-- **Jordan 不等式的用法形式**：`|t| ≤ 1/2 → 2 |t| ≤ |sin(π t)|`。
Mathlib 现成引理 `Real.mul_abs_le_abs_sin`（sin 在 `[0, π]` 的严格凹性推出）在 `x = π t` 处取值。 -/
theorem two_abs_le_abs_sin_pi_mul {t : ℝ} (h : |t| ≤ 1/2) :
    2 * |t| ≤ |Real.sin (Real.pi * t)| := by
  have hp : 0 ≤ Real.pi := Real.pi_nonneg
  have hx : |Real.pi * t| ≤ Real.pi / 2 := by
    calc |Real.pi * t| = Real.pi * |t| := by rw [abs_mul, abs_of_nonneg hp]
      _ ≤ Real.pi * (1 / 2) := by gcongr
      _ = Real.pi / 2 := by ring
  have h2 : 2 / Real.pi * |Real.pi * t| = 2 * |t| := by
    rw [abs_mul, abs_of_nonneg hp]
    field_simp
  linarith [Real.mul_abs_le_abs_sin hx]

/-- **任务 A 主定理**：`|t| ≤ 1/2` 时 `4 |t| ≤ ‖E t - 1‖`。
与 ModuleWeyl2 的上界 `‖E t - 1‖ ≤ 2π|t|` 合并得 `2|t| ≤ π⁻¹‖E t - 1‖ ≤ ‖E t - 1‖/(2)` 型双侧夹逼；
本下界正是 Weyl 差分不等式里 `‖e(hα) - 1‖⁻¹ ≤ (4 h |α|)⁻¹` 型求和所需的形状。 -/
theorem norm_E_sub_one_ge {t : ℝ} (h : |t| ≤ 1/2) : 4 * |t| ≤ ‖E t - 1‖ := by
  rw [norm_E_sub_one_eq_two_abs_sin]
  linarith [two_abs_le_abs_sin_pi_mul h]

/-! ## 任务 B：Dirichlet 逼近形状 -/

/-- **任务 B 形状（实数 `U ≥ 1` 版）**：`∃ q : ℕ, 1 ≤ q ≤ U, ∃ m : ℤ, |q t - m| ≤ 1/U`。
由 Mathlib 现成的鸽笼定理 `Real.exists_nat_abs_mul_sub_round_le`
（给出 `q ≤ n`、误差 `1/(n+1)`）取 `n = ⌊U⌋₊` 即得：`q ≤ ⌊U⌋₊ ≤ U`，
且 `U < ⌊U⌋₊ + 1` 给出 `1/(⌊U⌋₊ + 1) < 1/U`。 -/
theorem exists_nat_abs_mul_sub_le_of_one_le {t U : ℝ} (hU : 1 ≤ U) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ U ∧ ∃ m : ℤ, |(q : ℝ) * t - m| ≤ 1 / U := by
  obtain ⟨q, hq0, hqle, hq⟩ :=
    Real.exists_nat_abs_mul_sub_round_le (n := ⌊U⌋₊) t (Nat.floor_pos.mpr hU)
  refine ⟨q, Nat.succ_le_of_lt hq0,
    (Nat.cast_le.mpr hqle).trans (Nat.floor_le (by linarith)), round (↑q * t), ?_⟩
  exact le_trans hq (one_div_le_one_div_of_le (by linarith) (Nat.lt_floor_add_one U).le)

end HuaModules

