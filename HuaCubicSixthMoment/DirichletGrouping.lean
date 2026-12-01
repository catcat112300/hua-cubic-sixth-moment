/-
  ModuleDirichlet.lean — Dirichlet 逼近 ⇒ `∑ min M (1/‖h t‖)` 有界（Weyl 6b 级小步）。
  自足：只 import Mathlib，不依赖仓库模块。无 sorry / axiom / native_decide。
-/
import Mathlib

open scoped BigOperators

noncomputable section

namespace HuaModules

/-- 到最近整数（`⌊x + 1/2⌋`，half-up 取整）的距离。 -/
noncomputable def distInt (x : ℝ) : ℝ := |x - (Int.floor (x + 1 / 2) : ℝ)|

theorem distInt_le_half (x : ℝ) : distInt x ≤ 1 / 2 := by
  have h1 : (⌊x + 1 / 2⌋ : ℝ) ≤ x + 1 / 2 := Int.floor_le _
  have h2 : x + 1 / 2 < (⌊x + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  simp only [distInt]
  rw [abs_le]
  constructor <;> linarith

theorem distInt_int_add (m : ℤ) (x : ℝ) : distInt (m + x) = distInt x := by
  have hf : ⌊(m : ℝ) + x + 1 / 2⌋ = ⌊x + 1 / 2⌋ + m := by
    rw [Int.floor_eq_iff]
    constructor <;> push_cast
      <;> linarith [Int.floor_le (x + 1 / 2), Int.lt_floor_add_one (x + 1 / 2)]
  simp only [distInt, hf]
  congr 1
  push_cast
  ring

/-- `⌊x+1/2⌋` 是最近整数：到它的距离不超过到任何整数的距离。 -/
theorem distInt_le_abs_sub_int (x : ℝ) (k : ℤ) : distInt x ≤ |x - (k : ℝ)| := by
  set m : ℤ := Int.floor (x + 1 / 2) with hm
  have hd : distInt x = |x - (m : ℝ)| := rfl
  have hle : (m : ℝ) ≤ x + 1 / 2 := Int.floor_le _
  have hlt : x + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have h1 : -(1 / 2 : ℝ) ≤ x - m := by linarith
  have h2 : x - m ≤ 1 / 2 := by linarith
  have hle' : distInt x ≤ 1 / 2 := distInt_le_half x
  rcases Int.lt_trichotomy k m with h | h | h
  · have hk : (k : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast (Int.lt_iff_add_one_le.mp h)
    have h3 : |x - (k : ℝ)| = x - k := abs_of_nonneg (by linarith)
    rw [h3]
    linarith
  · rw [h]
    rw [← hd]
  · have hk : (m : ℝ) + 1 ≤ (k : ℝ) := by
      exact_mod_cast (Int.lt_iff_add_one_le.mp h)
    have hxk : x - (k : ℝ) < 0 := by linarith
    have h3 : |x - (k : ℝ)| = k - x := by
      rw [abs_of_neg hxk]
      ring
    rw [h3]
    linarith

/-- `distInt` 的 1-Lipschitz 性（单侧）。 -/
theorem distInt_le_distInt_add_abs (x y : ℝ) :
    distInt x ≤ distInt y + |x - y| := by
  have hd : distInt y = |y - (Int.floor (y + 1 / 2) : ℝ)| := rfl
  calc distInt x ≤ |x - (Int.floor (y + 1 / 2) : ℝ)| :=
      distInt_le_abs_sub_int x _
    _ = |(y - (Int.floor (y + 1 / 2) : ℝ)) + (x - y)| := by congr 1; ring
    _ ≤ |y - (Int.floor (y + 1 / 2) : ℝ)| + |x - y| := abs_add_le _ _
    _ = distInt y + |x - y| := by rw [hd]

/-- 互素情形：`0 < h < q`、`gcd a q = 1` 时 `h a / q` 到最近整数距离 `≥ 1/q`。 -/
theorem distInt_ge_of_coprime (q : ℕ) (hq : 0 < q) (a : ℤ) (hgcd : Int.gcd a q = 1)
    (h : ℕ) (hh : 0 < h) (hhq : h < q) :
    1 / (q : ℝ) ≤ distInt ((h : ℝ) * (a : ℝ) / (q : ℝ)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  set x : ℝ := (h : ℝ) * (a : ℝ) / (q : ℝ) with hx
  set m : ℤ := Int.floor (x + 1 / 2) with hm
  have hd : distInt x = |x - (m : ℝ)| := rfl
  by_contra hlt
  have hlt' : |x - (m : ℝ)| < 1 / (q : ℝ) := by
    rw [← hd]
    linarith
  have hq : (q : ℝ) * (x - m) = (h : ℝ) * a - (q : ℝ) * m := by
    rw [hx]
    field_simp
  have hprod : |(h : ℝ) * a - (q : ℝ) * m| < 1 := by
    rw [← hq, abs_mul, abs_of_nonneg (le_of_lt hqR)]
    exact (mul_lt_mul_of_pos_left hlt' hqR).trans_eq (by field_simp)
  have hn : (h : ℤ) * a - (q : ℤ) * m = 0 := by
    have h1 : |((h : ℤ) * a - (q : ℤ) * m : ℝ)| < 1 := by simpa using hprod
    have h2 : |((h : ℤ) * a - (q : ℤ) * m : ℤ)| < 1 := by exact_mod_cast h1
    rcases abs_lt.mp h2 with ⟨l1, l2⟩
    omega
  have hma : (h : ℤ) * a = (q : ℤ) * m := by linarith
  have hb : (1 : ℤ) = a * Int.gcdA a q + (q : ℤ) * Int.gcdB a q := by
    rw [← Int.gcd_eq_gcd_ab a q, hgcd]
    norm_cast
  have hqdh : (q : ℤ) ∣ (h : ℤ) := by
    refine ⟨m * Int.gcdA a q + (h : ℤ) * Int.gcdB a q, ?_⟩
    calc (h : ℤ) = (h : ℤ) * (a * Int.gcdA a q + (q : ℤ) * Int.gcdB a q) := by
          rw [← hb, mul_one]
      _ = (h * a) * Int.gcdA a q + (q : ℤ) * ((h : ℤ) * Int.gcdB a q) := by ring
      _ = (q * m) * Int.gcdA a q + (q : ℤ) * ((h : ℤ) * Int.gcdB a q) := by rw [hma]
      _ = (q : ℤ) * (m * Int.gcdA a q + (h : ℤ) * Int.gcdB a q) := by ring
  have hle : (q : ℤ) ≤ (h : ℤ) := Int.le_of_dvd (by exact_mod_cast hh) hqdh
  have hgt : (h : ℤ) < (q : ℤ) := by exact_mod_cast hhq
  linarith

/-- 单项界：主定理假设下 `min M (1 / distInt (h t)) ≤ 2 q`（`h ∈ [1, H]`）。 -/
theorem min_one_div_distInt_le (q : ℕ) (hq : 0 < q) (a : ℤ) (hgcd : Int.gcd a q = 1)
    (t : ℝ) (ht : |t - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2)) (H : ℕ) (hH1 : 1 ≤ H)
    (hHq : (H : ℝ) ≤ (q : ℝ) / 2) (M : ℝ) (h : ℕ) (hh1 : 1 ≤ h) (hhH : h ≤ H) :
    min M (1 / distInt ((h : ℝ) * t)) ≤ 2 * (q : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hc1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
  have hcH : (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast hhH
  have hltq : h < q := by
    have : (h : ℝ) < (q : ℝ) := by
      have : (q : ℝ) / 2 < (q : ℝ) := half_lt_self hqR
      linarith
    exact_mod_cast this
  have hd : 1 / (2 * (q : ℝ)) ≤ distInt ((h : ℝ) * t) := by
    have d1 : 1 / (q : ℝ) ≤ distInt ((h : ℝ) * (a : ℝ) / (q : ℝ)) :=
      distInt_ge_of_coprime q hq a hgcd h (by linarith) hltq
    have d2 : distInt ((h : ℝ) * (a : ℝ) / (q : ℝ)) ≤
        distInt ((h : ℝ) * t) + |(h : ℝ) * (a : ℝ) / (q : ℝ) - (h : ℝ) * t| :=
      distInt_le_distInt_add_abs _ _
    have d3 : |(h : ℝ) * (a : ℝ) / (q : ℝ) - (h : ℝ) * t| ≤ 1 / (2 * (q : ℝ)) := by
      have key : (h : ℝ) * (a : ℝ) / (q : ℝ) - (h : ℝ) * t =
          (h : ℝ) * ((a : ℝ) / (q : ℝ) - t) := by
        field_simp
      rw [key, abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (h : ℝ)), abs_sub_comm]
      have q2p : (0 : ℝ) < (q : ℝ) ^ 2 := pow_pos hqR 2
      have q2nn : (0 : ℝ) ≤ 1 / (q : ℝ) ^ 2 := (one_div_pos.mpr q2p).le
      have e1 : (h : ℝ) * |t - (a : ℝ) / (q : ℝ)| ≤ (h : ℝ) * (1 / (q : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left ht (by linarith)
      have e2 : (h : ℝ) * (1 / (q : ℝ) ^ 2) ≤ (H : ℝ) * (1 / (q : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hcH q2nn
      have e3 : (H : ℝ) * (1 / (q : ℝ) ^ 2) ≤ (q : ℝ) / 2 * (1 / (q : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hHq q2nn
      have e4 : (q : ℝ) / 2 * (1 / (q : ℝ) ^ 2) = 1 / (2 * (q : ℝ)) := by
        field_simp
      linarith
    have heq : 1 / (q : ℝ) - 1 / (2 * (q : ℝ)) = 1 / (2 * (q : ℝ)) := by
      field_simp
      ring
    linarith
  have hinv : 1 / distInt ((h : ℝ) * t) ≤ 2 * (q : ℝ) := by
    have h2q : (0 : ℝ) < 2 * (q : ℝ) := mul_pos (by norm_num : (0 : ℝ) < 2) hqR
    have dpos : 0 < distInt ((h : ℝ) * t) := by
      have h0 : (0 : ℝ) < 1 / (2 * (q : ℝ)) := one_div_pos.mpr h2q
      linarith
    calc 1 / distInt ((h : ℝ) * t) ≤ 1 / (1 / (2 * (q : ℝ))) :=
        (one_div_le_one_div dpos (one_div_pos.mpr h2q)).mpr hd
      _ = 2 * (q : ℝ) := by field_simp
  exact (min_le_right _ _).trans hinv

/-- 主定理：`∑_{h=1}^{H} min M (1/‖h t‖) ≤ 2 q H`。 -/
theorem sum_min_dist_le (q : ℕ) (hq : 0 < q) (a : ℤ) (hgcd : Int.gcd a q = 1) (t : ℝ)
    (ht : |t - (a : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2)) (H : ℕ) (hH1 : 1 ≤ H)
    (hHq : (H : ℝ) ≤ (q : ℝ) / 2) (M : ℝ) (hM : 0 < M) :
    ∑ h ∈ Finset.Icc 1 H, min M (1 / distInt ((h : ℝ) * t)) ≤ (2 * (q : ℝ)) * (H : ℝ) := by
  have hsum : ∑ h ∈ Finset.Icc 1 H, min M (1 / distInt ((h : ℝ) * t)) ≤
      ∑ h ∈ Finset.Icc 1 H, (2 * (q : ℝ)) := by
    apply Finset.sum_le_sum
    intro h hmem
    rcases Finset.mem_Icc.mp hmem with ⟨hh1, hhH⟩
    exact min_one_div_distInt_le q hq a hgcd t ht H hH1 hHq M h hh1 hhH
  have hcard : ∑ h ∈ Finset.Icc 1 H, (2 * (q : ℝ)) = (2 * (q : ℝ)) * (H : ℝ) := by
    rw [Finset.sum_const]
    have hc : (Finset.Icc 1 H).card = H := by
      rw [Nat.card_Icc]
      omega
    rw [hc, nsmul_eq_mul]
    ring
  exact hsum.trans hcard.le

end HuaModules
