/-
  ModuleI9.lean

  8d-iii：第八矩 `∫₀¹ ‖S θ‖⁸ ≤ C·N^(5+η)`。

  结构：
  §0–§6 = `ModuleI8a.lean` 全文（namespace 改 `HuaI9`，含 8d-i 主定理
  `norm_pow_four_le_cos_sum`）；
  §2'–§4' = `ModuleI8b.lean` 的除数界与两条 `cCount` 纤维界
  （`cCount_zero_le`、`exists_cCount_le_rpow` 及其专属辅助引理，去重）；
  §5' = `ModuleI4.lean` 的正交性与碰撞计数机器（任务说明称
  `integral_exp_int_two_pi` 在 I8a 顶部，实际在 I4，故一并复制）；
  §7 = 新内容：`rCount`、`integral_normSq_sq_mul_E`、`rCount_sum_le`、
  `rCount_zero_le`、`integral_normSq_four_mul_cos`、`eighth_moment_le`。

  纯 Mathlib。
-/
import Mathlib

open scoped BigOperators ComplexConjugate Interval
open Finset Nat Real

namespace HuaI9

/-! ## 0. 加性特征（照抄 ModuleI4.lean 的写法） -/

/-- 加性特征 `t ↦ e^{2πit}`。 -/
noncomputable irreducible_def E (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

lemma phase_add (u v : ℝ) : E (u + v) = E u * E v := by
  rw [E_def, E_def, E_def, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eneg (x : ℝ) : conj (E x) = E (-x) := by
  rw [E_def, E_def, ← Complex.exp_conj]
  congr 1
  push_cast
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- `(E x).re = cos (2πx)`。 -/
lemma E_re (x : ℝ) : (E x).re = Real.cos (2 * Real.pi * x) := by
  have h : E x = Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I) := by
    rw [E_def]
    congr 1
    push_cast
    ring
  rw [h, Complex.exp_mul_I]
  simp only [Complex.add_re, Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
    Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
  ring

noncomputable def goldbachSum (f : ℤ → ℤ) (A : Finset ℤ) (t : ℝ) : ℂ :=
  ∑ n ∈ A, E ((f n : ℝ) * t)

/-- 计数：c v = #{(x,h,l) : 1 ≤ x ≤ N, 1 ≤ x+h ≤ N, 1 ≤ x+l ≤ N, 1 ≤ x+h+l ≤ N, 3*h*l*(2*x+h+l) = v} -/
noncomputable def cCount (N : ℕ) (v : ℤ) : ℕ :=
  (((Finset.Icc (1:ℤ) (N:ℤ)).product
      ((Finset.Icc (-(N:ℤ)) (N:ℤ)).product (Finset.Icc (-(N:ℤ)) (N:ℤ)))).filter
    (fun t : ℤ × ℤ × ℤ =>
      1 ≤ t.1 ∧ t.1 ≤ (N:ℤ) ∧ 1 ≤ t.1 + t.2.1 ∧ t.1 + t.2.1 ≤ (N:ℤ)
      ∧ 1 ≤ t.1 + t.2.2 ∧ t.1 + t.2.2 ≤ (N:ℤ)
      ∧ 1 ≤ t.1 + t.2.1 + t.2.2 ∧ t.1 + t.2.1 + t.2.2 ≤ (N:ℤ)
      ∧ 3 * t.2.1 * t.2.2 * (2 * t.1 + t.2.1 + t.2.2) = v)).card

/-! ## 1. 指标集 -/

/-- `x ∈ [1,N]`。 -/
def A (N : ℕ) : Finset ℤ := Finset.Icc (1 : ℤ) (N : ℤ)

/-- 差分范围 `h, l ∈ [−N, N]`。 -/
def H (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)

/-- `v` 的取值范围 `[−12N³, 12N³]`。 -/
def V (N : ℕ) : Finset ℤ := Finset.Icc (-(12 * (N : ℤ) ^ 3)) (12 * (N : ℤ) ^ 3)

/-- 值函数 `v(x,h,l) = 3·h·l·(2x+h+l)`。 -/
def vVal (t : ℤ × ℤ × ℤ) : ℤ := 3 * t.2.1 * t.2.2 * (2 * t.1 + t.2.1 + t.2.2)

/-- `cCount` 中除 `vVal = v` 之外的区间条件（命题形式，便于陈述）。 -/
def boxConds (N : ℕ) (t : ℤ × ℤ × ℤ) : Prop :=
  1 ≤ t.1 ∧ t.1 ≤ (N : ℤ) ∧ 1 ≤ t.1 + t.2.1 ∧ t.1 + t.2.1 ≤ (N : ℤ)
  ∧ 1 ≤ t.1 + t.2.2 ∧ t.1 + t.2.2 ≤ (N : ℤ)
  ∧ 1 ≤ t.1 + t.2.1 + t.2.2 ∧ t.1 + t.2.1 + t.2.2 ≤ (N : ℤ)

/-- `cCount` 计数的三元组集合（判定式内联以保证可判定性）。 -/
def Trip (N : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  ((A N) ×ˢ ((H N) ×ˢ (H N))).filter (fun t : ℤ × ℤ × ℤ =>
    1 ≤ t.1 ∧ t.1 ≤ (N : ℤ) ∧ 1 ≤ t.1 + t.2.1 ∧ t.1 + t.2.1 ≤ (N : ℤ)
    ∧ 1 ≤ t.1 + t.2.2 ∧ t.1 + t.2.2 ≤ (N : ℤ)
    ∧ 1 ≤ t.1 + t.2.1 + t.2.2 ∧ t.1 + t.2.1 + t.2.2 ≤ (N : ℤ))

/-- 固定 `(h,l)` 时 `x` 的纤维：`x, x+h, x+l, x+h+l` 全在 `[1,N]` 内。 -/
def X (N : ℕ) (h l : ℤ) : Finset ℤ :=
  ((A N).filter (fun x => x + h ∈ A N)).filter (fun x => x + l ∈ A N ∧ x + h + l ∈ A N)

/-- 内层和 `T h = Σ_{x : x, x+h ∈ [1,N]} E(θ · h(3x²+3xh+h²))`。 -/
noncomputable def T (N : ℕ) (h : ℤ) (θ : ℝ) : ℂ :=
  ∑ x ∈ (A N).filter (fun x => x + h ∈ A N),
    E ((((h * (3 * x ^ 2 + 3 * x * h + h ^ 2) : ℤ)) : ℝ) * θ)

lemma card_H (N : ℕ) : (H N).card = 2 * N + 1 := by
  rw [H]
  apply Nat.cast_inj (R := ℤ) |>.mp
  rw [Int.card_Icc_of_le (-(N : ℤ)) (N : ℤ) (by omega)]
  push_cast
  ring

lemma mem_T (N : ℕ) (x h l : ℤ) :
    (x, h, l) ∈ Trip N ↔
      1 ≤ x ∧ x ≤ (N : ℤ) ∧ -(N : ℤ) ≤ h ∧ h ≤ (N : ℤ) ∧ -(N : ℤ) ≤ l ∧ l ≤ (N : ℤ)
      ∧ 1 ≤ x + h ∧ x + h ≤ (N : ℤ) ∧ 1 ≤ x + l ∧ x + l ≤ (N : ℤ)
      ∧ 1 ≤ x + h + l ∧ x + h + l ≤ (N : ℤ) := by
  simp only [Trip, A, H, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  omega

/-! ## 2. 三重和摊平 -/

/-- 摊平：按 `(h,l,x)` 的迭代和 = 三元组集合上的和。 -/
lemma sum_Tri (N : ℕ) (f : ℤ × ℤ × ℤ → ℂ) :
    ∑ t ∈ Trip N, f t = ∑ h ∈ H N, ∑ l ∈ H N, ∑ x ∈ X N h l, f (x, h, l) := by
  have hX : ∀ (h l : ℤ),
      X N h l = (A N).filter (fun x => x + h ∈ A N ∧ x + l ∈ A N ∧ x + h + l ∈ A N) := by
    intro h l
    unfold X
    rw [Finset.filter_filter]
  have hflt : ∀ (h l : ℤ), (A N).filter (fun x : ℤ =>
      1 ≤ x ∧ x ≤ (N : ℤ) ∧ 1 ≤ x + h ∧ x + h ≤ (N : ℤ)
      ∧ 1 ≤ x + l ∧ x + l ≤ (N : ℤ)
      ∧ 1 ≤ x + h + l ∧ x + h + l ≤ (N : ℤ)) = X N h l := by
    intro h l
    rw [hX]
    refine Finset.filter_congr (fun x hx => ?_)
    simp only [A, Finset.mem_Icc] at hx ⊢
    omega
  calc ∑ t ∈ Trip N, f t
      = ∑ t ∈ A N ×ˢ (H N ×ˢ H N),
          if 1 ≤ t.1 ∧ t.1 ≤ (N : ℤ) ∧ 1 ≤ t.1 + t.2.1 ∧ t.1 + t.2.1 ≤ (N : ℤ)
            ∧ 1 ≤ t.1 + t.2.2 ∧ t.1 + t.2.2 ≤ (N : ℤ)
            ∧ 1 ≤ t.1 + t.2.1 + t.2.2 ∧ t.1 + t.2.1 + t.2.2 ≤ (N : ℤ)
          then f t else 0 := by
        unfold Trip
        rw [Finset.sum_filter]
    _ = ∑ x ∈ A N, ∑ h ∈ H N, ∑ l ∈ H N,
        if 1 ≤ x ∧ x ≤ (N : ℤ) ∧ 1 ≤ x + h ∧ x + h ≤ (N : ℤ)
          ∧ 1 ≤ x + l ∧ x + l ≤ (N : ℤ)
          ∧ 1 ≤ x + h + l ∧ x + h + l ≤ (N : ℤ)
        then f (x, h, l) else 0 := by
        rw [Finset.sum_product]
        refine sum_congr rfl (fun x _ => ?_)
        rw [Finset.sum_product]
    _ = ∑ h ∈ H N, ∑ l ∈ H N, ∑ x ∈ A N,
        if 1 ≤ x ∧ x ≤ (N : ℤ) ∧ 1 ≤ x + h ∧ x + h ≤ (N : ℤ)
          ∧ 1 ≤ x + l ∧ x + l ≤ (N : ℤ)
          ∧ 1 ≤ x + h + l ∧ x + h + l ≤ (N : ℤ)
        then f (x, h, l) else 0 := by
        rw [Finset.sum_comm_cycle, Finset.sum_comm_cycle]
    _ = ∑ h ∈ H N, ∑ l ∈ H N, ∑ x ∈ X N h l, f (x, h, l) := by
        refine sum_congr rfl (fun h _ => sum_congr rfl (fun l _ => ?_))
        rw [← Finset.sum_filter, hflt]

/-! ## 3. 按差分 h = n − m 重排二重和（照抄 ModuleWeyl2.lean） -/

/-- 差分集 `{a - b | a, b ∈ A}`，显式写成 image（本版本 Mathlib 的 `Finset` 没有 `Sub` 实例）。 -/
def diffSet (A : Finset ℤ) : Finset ℤ := (A ×ˢ A).image fun p : ℤ × ℤ => p.1 - p.2

lemma mem_diffSet (A : Finset ℤ) (y : ℤ) :
    y ∈ diffSet A ↔ ∃ a ∈ A, ∃ b ∈ A, a - b = y := by
  rw [diffSet, Finset.mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp' := Finset.mem_product.mp hp
    exact ⟨p.1, hp'.1, p.2, hp'.2, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

/-- Reindexing lemma: a sum over `A × A` regrouped by the difference `h = n - m`.
The fibre over `h` is `{m ∈ A | m + h ∈ A}`, matched with `n = m + h`. -/
theorem sum_pair_sub (A : Finset ℤ) (f : ℤ × ℤ → ℂ) :
    ∑ x ∈ A ×ˢ A, f x
      = ∑ h ∈ diffSet A, ∑ m ∈ A.filter (fun m => m + h ∈ A), f (m + h, m) := by
  have hbij : ∑ x ∈ A ×ˢ A, f x
      = ∑ p ∈ ((diffSet A) ×ˢ A).filter (fun p : ℤ × ℤ => p.2 + p.1 ∈ A),
          f (p.2 + p.1, p.2) := by
    refine Finset.sum_bij (fun x _ => (x.1 - x.2, x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_product] at hx
      simp only [Finset.mem_filter, Finset.mem_product]
      obtain ⟨hx1, hx2⟩ := hx
      refine ⟨⟨?_, hx2⟩, ?_⟩
      · exact (mem_diffSet A _).mpr ⟨x.1, hx1, x.2, hx2, rfl⟩
      · have h : x.2 + (x.1 - x.2) = x.1 := by ring
        rw [h]
        exact hx1
    · intro x1 _ x2 _ heq
      rw [Prod.mk.injEq] at heq
      obtain ⟨h1, h2⟩ := heq
      have h1' : x1.1 = x2.1 := by omega
      exact Prod.ext h1' h2
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp
      refine ⟨(p.2 + p.1, p.2), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨hp3, hp2⟩
      · refine Prod.ext ?_ ?_
        · ring
        · rfl
    · intro x hx
      rw [Finset.mem_product] at hx
      have h : (x.2 + (x.1 - x.2), x.2) = x := by
        refine Prod.ext ?_ ?_
        · ring
        · rfl
      rw [h]
  rw [hbij]
  rw [Finset.sum_filter]
  rw [Finset.sum_product]
  simp only [Finset.sum_filter]

/-! ## 4. 平方范数展开 -/

/-- `‖Σ_x E(g(x)θ)‖²` 展开为 `s ×ˢ s` 上的二重和。 -/
lemma normSq_sum_E (s : Finset ℤ) (g : ℤ → ℤ) (θ : ℝ) :
    ((‖∑ x ∈ s, E (((g x : ℤ) : ℝ) * θ)‖ ^ 2 : ℝ) : ℂ)
      = ∑ p ∈ s ×ˢ s, E ((((g p.1 - g p.2 : ℤ) : ℝ) * θ)) := by
  have hconj : conj (∑ x ∈ s, E (((g x : ℤ) : ℝ) * θ))
      = ∑ x ∈ s, E ((((-g x : ℤ) : ℝ) * θ)) := by
    rw [map_sum]
    refine sum_congr rfl (fun x _ => ?_)
    rw [eneg]
    congr 1
    push_cast
    ring
  have sqnorm : ((‖∑ x ∈ s, E (((g x : ℤ) : ℝ) * θ)‖ ^ 2 : ℝ) : ℂ)
      = (∑ x ∈ s, E (((g x : ℤ) : ℝ) * θ)) * conj (∑ x ∈ s, E (((g x : ℤ) : ℝ) * θ)) := by
    rw [Complex.mul_conj', Complex.ofReal_pow]
  rw [sqnorm, hconj, Finset.sum_mul_sum, Finset.sum_product]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  rw [← phase_add]
  congr 1
  push_cast
  ring

/-- 按差分 `h = y − x` 重排：`((‖S‖² : ℝ) : ℂ) = Σ_{h ∈ [−N,N]} T h`。 -/
lemma normSq_eq_shift_sum (N : ℕ) (θ : ℝ) :
    ((‖goldbachSum (fun n : ℤ => n ^ 3) (A N) θ‖ ^ 2 : ℝ) : ℂ) = ∑ h ∈ H N, T N h θ := by
  have h1 : goldbachSum (fun n : ℤ => n ^ 3) (A N) θ = ∑ x ∈ A N, E (((x ^ 3 : ℤ) : ℝ) * θ) :=
    rfl
  have hd : ((‖goldbachSum (fun n : ℤ => n ^ 3) (A N) θ‖ ^ 2 : ℝ) : ℂ)
      = ∑ p ∈ A N ×ˢ A N, E ((((p.1 ^ 3 - p.2 ^ 3 : ℤ) : ℝ) * θ)) := by
    rw [h1]
    exact normSq_sum_E (A N) (fun x => x ^ 3) θ
  rw [hd, sum_pair_sub (A N) (fun p : ℤ × ℤ => E ((((p.1 ^ 3 - p.2 ^ 3 : ℤ) : ℝ) * θ)))]
  refine (Finset.sum_subset (s₂ := H N) ?_ ?_).trans ?_
  · intro y hy
    rw [mem_diffSet] at hy
    obtain ⟨a, ha, b, hb, rfl⟩ := hy
    simp only [A, H, Finset.mem_Icc] at ha hb ⊢
    omega
  · intro l hl hn
    have h0 : (A N).filter (fun m => m + l ∈ A N) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x hx hxl =>
        hn ((mem_diffSet _ _).mpr ⟨x + l, hxl, x, hx, by ring⟩)
    rw [h0, sum_empty]
  · refine sum_congr rfl (fun h _ => ?_)
    unfold T
    refine sum_congr rfl (fun m _ => ?_)
    show E ((((m + h) ^ 3 - m ^ 3 : ℤ) : ℝ) * θ) =
      E ((((h * (3 * m ^ 2 + 3 * m * h + h ^ 2) : ℤ)) : ℝ) * θ)
    refine congrArg E (congrArg (fun z : ℤ => (z : ℝ) * θ) ?_)
    ring

/-- `((‖T h‖² : ℝ) : ℂ) = Σ_{l ∈ [−N,N]} Σ_{x ∈ X h l} E(θ · v(x,h,l))`。 -/
lemma normSq_T (N : ℕ) (h : ℤ) (θ : ℝ) :
    ((‖T N h θ‖ ^ 2 : ℝ) : ℂ)
      = ∑ l ∈ H N, ∑ x ∈ X N h l, E ((((vVal (x, h, l) : ℤ) : ℝ) * θ)) := by
  set s : Finset ℤ := (A N).filter (fun x => x + h ∈ A N) with hs
  set g : ℤ → ℤ := fun x => h * (3 * x ^ 2 + 3 * x * h + h ^ 2)
  have hT : T N h θ = ∑ x ∈ s, E (((g x : ℤ) : ℝ) * θ) := rfl
  have hXeq : ∀ l : ℤ, s.filter (fun x => x + l ∈ s) = X N h l := by
    intro l
    unfold X
    refine Finset.filter_congr (fun x hx => ?_)
    rw [hs, Finset.mem_filter]
    rw [show x + l + h = x + h + l from by ring]
  rw [hT, normSq_sum_E, sum_pair_sub s (fun p : ℤ × ℤ => E ((((g p.1 - g p.2 : ℤ) : ℝ) * θ)))]
  refine (Finset.sum_subset (s₂ := H N) ?_ ?_).trans ?_
  · intro y hy
    have hss : s ⊆ A N := Finset.filter_subset _ _
    rw [mem_diffSet] at hy
    obtain ⟨a, ha, b, hb, rfl⟩ := hy
    have ha' := Finset.mem_of_subset hss ha
    have hb' := Finset.mem_of_subset hss hb
    simp only [A, H, Finset.mem_Icc] at ha' hb' ⊢
    omega
  · intro l hl hn
    have h0 : s.filter (fun x => x + l ∈ s) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x hx hxl =>
        hn ((mem_diffSet _ _).mpr ⟨x + l, hxl, x, hx, by ring⟩)
    rw [h0, sum_empty]
  · refine sum_congr rfl (fun l _ => ?_)
    rw [← hXeq l]
    refine sum_congr rfl (fun x _ => ?_)
    show E ((((g (x + l) - g x : ℤ) : ℝ) * θ)) = E ((((vVal (x, h, l) : ℤ) : ℝ) * θ))
    refine congrArg E (congrArg (fun z : ℤ => (z : ℝ) * θ) ?_)
    unfold g vVal
    ring

/-! ## 5. 取值范围与按 v 归并 -/

lemma vVal_bound (N : ℕ) (t : ℤ × ℤ × ℤ) (ht : t ∈ Trip N) : vVal t ∈ V N := by
  obtain ⟨hx1, hxN, hh1, hhN, hl1, hlN, hxy1, hxyN, hxl1, hxlN, hxyz1, hxyzN⟩ :=
    (mem_T N t.1 t.2.1 t.2.2).mp ht
  have hN0 : (0 : ℤ) ≤ N := Nat.cast_nonneg N
  have hh : |t.2.1| ≤ (N : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  have hl : |t.2.2| ≤ (N : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  have hs : |2 * t.1 + t.2.1 + t.2.2| ≤ 4 * (N : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
  have h1 : |t.2.1| * |t.2.2| ≤ (N : ℤ) * N := by
    nlinarith [abs_nonneg (t.2.1), abs_nonneg (t.2.2)]
  have h2 : |t.2.1| * |t.2.2| * |2 * t.1 + t.2.1 + t.2.2| ≤ (N : ℤ) * N * (4 * N) := by
    nlinarith [abs_nonneg (2 * t.1 + t.2.1 + t.2.2),
      mul_nonneg (abs_nonneg (t.2.1)) (abs_nonneg (t.2.2))]
  have hstep : |vVal t| = 3 * (|t.2.1| * |t.2.2| * |2 * t.1 + t.2.1 + t.2.2|) := by
    unfold vVal
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℤ) < 3)]
    ring
  have hv : |vVal t| ≤ 12 * (N : ℤ) ^ 3 := by
    rw [hstep]
    refine (mul_le_mul_of_nonneg_left h2 (by norm_num)).trans (le_of_eq ?_)
    ring
  rw [V]
  exact Finset.mem_Icc.mpr (abs_le.mp hv)

lemma cCount_eq (N : ℕ) (v : ℤ) : cCount N v = ((Trip N).filter (fun t => vVal t = v)).card := by
  unfold cCount Trip
  rw [Finset.filter_filter]
  congr 1
  refine Finset.filter_congr (fun t ht => ?_)
  simp only [vVal]
  tauto

/-- 按 `v` 归并：三重余弦和 = `Σ_v c_v cos(2πvθ)`。 -/
lemma sum_Tri_cos (N : ℕ) (θ : ℝ) :
    ∑ t ∈ Trip N, Real.cos (2 * Real.pi * (((vVal t : ℤ) : ℝ) * θ))
      = ∑ v ∈ V N, (cCount N v : ℝ) * Real.cos (2 * Real.pi * ((v : ℝ) * θ)) := by
  have hmaps : ∀ t ∈ Trip N, vVal t ∈ V N := fun t ht => vVal_bound N t ht
  calc ∑ t ∈ Trip N, Real.cos (2 * Real.pi * (((vVal t : ℤ) : ℝ) * θ))
      = ∑ v ∈ V N, ∑ t ∈ (Trip N).filter (fun t => vVal t = v),
          Real.cos (2 * Real.pi * ((v : ℝ) * θ)) :=
        (Finset.sum_fiberwise_of_maps_to' hmaps
          (fun v => Real.cos (2 * Real.pi * ((v : ℝ) * θ)))).symm
    _ = ∑ v ∈ V N, ((Trip N).filter (fun t => vVal t = v)).card •
          Real.cos (2 * Real.pi * ((v : ℝ) * θ)) := by simp_rw [Finset.sum_const]
    _ = ∑ v ∈ V N, (cCount N v : ℝ) * Real.cos (2 * Real.pi * ((v : ℝ) * θ)) := by
        simp_rw [nsmul_eq_mul, ← cCount_eq]

/-! ## 6. 组装 -/

/-- 核心等式：`Σ_h ‖T h‖² = Σ_v c_v cos(2πvθ)`（实数域上）。 -/
lemma sum_T_sq_eq_cos (N : ℕ) (θ : ℝ) :
    (∑ h ∈ H N, ‖T N h θ‖ ^ 2 : ℝ)
      = ∑ v ∈ V N, (cCount N v : ℝ) * Real.cos (2 * Real.pi * (v : ℝ) * θ) := by
  have hC : (∑ h ∈ H N, ((‖T N h θ‖ ^ 2 : ℝ) : ℂ))
      = ∑ t ∈ Trip N, E (((vVal t : ℤ) : ℝ) * θ) := by
    simp only [normSq_T]
    rw [sum_Tri N (fun t => E (((vVal t : ℤ) : ℝ) * θ))]
  have hre := congrArg Complex.re hC
  simp only [Complex.re_sum, Complex.ofReal_re, E_re] at hre
  rw [hre, sum_Tri_cos]
  refine sum_congr rfl (fun v _ => congrArg (fun x : ℝ => (cCount N v : ℝ) * x) ?_)
  congr 1
  ring

/-- 四次矩：`‖S‖⁴ ≤ #H · Σ_h ‖T h‖²`。 -/
lemma norm_four_le (N : ℕ) (θ : ℝ) :
    ‖goldbachSum (fun n : ℤ => n ^ 3) (A N) θ‖ ^ 4
      ≤ (#(H N) : ℝ) * ∑ h ∈ H N, ‖T N h θ‖ ^ 2 := by
  have hsq := normSq_eq_shift_sum N θ
  have hz : ‖((‖goldbachSum (fun n : ℤ => n ^ 3) (A N) θ‖ ^ 2 : ℝ) : ℂ)‖
      = ‖goldbachSum (fun n : ℤ => n ^ 3) (A N) θ‖ ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 2)]
  have h4 : ‖goldbachSum (fun n : ℤ => n ^ 3) (A N) θ‖ ^ 4 = ‖∑ h ∈ H N, T N h θ‖ ^ 2 := by
    have hr (r : ℝ) : r ^ 4 = (r ^ 2) ^ 2 := by ring
    rw [hr, ← hz, hsq]
  calc ‖goldbachSum (fun n : ℤ => n ^ 3) (A N) θ‖ ^ 4
      = ‖∑ h ∈ H N, T N h θ‖ ^ 2 := h4
    _ ≤ (∑ h ∈ H N, ‖T N h θ‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le (H N) (fun h => T N h θ)) 2
    _ ≤ #(H N) * ∑ h ∈ H N, ‖T N h θ‖ ^ 2 := sq_sum_le_card_mul_sum_sq

set_option linter.unusedVariables false in
theorem norm_pow_four_le_cos_sum
    (N : ℕ) (hN : 1 ≤ N) (θ : ℝ) :
    ‖goldbachSum (fun n : ℤ => n^3) (Finset.Icc (1:ℤ) (N:ℤ)) θ‖ ^ 4
      ≤ (2 * (N:ℝ) + 1) * ∑ v ∈ Finset.Icc (-(12 * (N:ℤ)^3)) (12 * (N:ℤ)^3),
          (cCount N v : ℝ) * Real.cos (2 * Real.pi * (v:ℝ) * θ) := by
  have hsum : (∑ v ∈ Finset.Icc (-(12 * (N : ℤ) ^ 3)) (12 * (N : ℤ) ^ 3),
      (cCount N v : ℝ) * Real.cos (2 * Real.pi * (v : ℝ) * θ)) = ∑ h ∈ H N, ‖T N h θ‖ ^ 2 :=
    (sum_T_sq_eq_cos N θ).symm
  rw [hsum]
  have hcard : (#(H N) : ℝ) = 2 * (N : ℝ) + 1 := by
    rw [card_H]
    push_cast
    ring
  calc ‖goldbachSum (fun n : ℤ => n ^ 3) (Finset.Icc (1 : ℤ) (N : ℤ)) θ‖ ^ 4
      ≤ #(H N) * ∑ h ∈ H N, ‖T N h θ‖ ^ 2 := norm_four_le N θ
    _ = (2 * (N : ℝ) + 1) * ∑ h ∈ H N, ‖T N h θ‖ ^ 2 := by rw [hcard]


/-! ## 2. 除数函数的次多项式界（照抄 ModuleI4.lean） -/

theorem card_divisors_eq_prod (n : ℕ) (hn : n ≠ 0) :
    (Nat.divisors n).card = n.primeFactors.prod (fun p => n.factorization p + 1) :=
  Nat.card_divisors hn

/-- `a + 1 ≤ 2 ^ a` for every natural `a`. -/
lemma succ_le_two_pow' (a : ℕ) : a + 1 ≤ 2 ^ a :=
  Nat.succ_le_of_lt a.lt_two_pow_self

/-- `(∏ x ∈ s, f x) ^ r = ∏ x ∈ s, f x ^ r` for `0 ≤ r` and nonnegative `f`. -/
lemma rpow_prod' [DecidableEq α] (r : ℝ) (_hr : 0 ≤ r) (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 ≤ f x) :
    (∏ x ∈ s, f x) ^ r = ∏ x ∈ s, f x ^ r := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s hat ih =>
      have hfa : 0 ≤ f a := hf a (by simp)
      have hs : ∀ x ∈ s, 0 ≤ f x := fun x hx => hf x (by simp [hx])
      have hp : 0 ≤ ∏ x ∈ s, f x := prod_nonneg hs
      rw [prod_insert hat, mul_rpow hfa hp, ih hs]
      exact (prod_insert (f := fun x => f x ^ r) hat).symm

/-- For every `η > 0` there is `C ≥ 1` with `a + 1 ≤ C * 2 ^ (a * η)` for all `a ≥ 1`. -/
lemma exists_forall_add_one_le_rpow_two_mul (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : ℕ, 1 ≤ a → (a : ℝ) + 1 ≤ C * (2 : ℝ) ^ (a * η) := by
  let A : ℕ := ⌈(2 : ℝ) / η⌉₊
  let C : ℝ := (A : ℝ) + 1
  have hA : (2 : ℝ) / η ≤ A := Nat.le_ceil _
  have hApos : (0 : ℝ) < A := by
    have h : (0 : ℝ) < 2 / η := by positivity
    linarith
  have hA1 : 1 ≤ A := by
    rcases Nat.eq_zero_or_pos A with hz | hz
    · rw [hz] at hA
      norm_num at hA
      have h : (0 : ℝ) < 2 / η := by positivity
      linarith
    · exact hz
  have hln : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this ⊢
    linarith
  have hexp_eta2 : Real.exp (η / 2) ≤ (2 : ℝ) ^ η := by
    have h6 : Real.exp (η / 2) ≤ Real.exp (η * Real.log 2) := by
      have h : (η : ℝ) / 2 = η * (1 / 2) := by ring
      rw [h]
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hln (le_of_lt hη))
    have h7 : Real.exp (η * Real.log 2) = (2 : ℝ) ^ η := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    linarith
  have hratio : ∀ b : ℕ, A ≤ b → (b : ℝ) + 2 ≤ (2 : ℝ) ^ η * ((b : ℝ) + 1) := by
    intro b hb
    have hbA : (A : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have h1 : (1 : ℝ) / ((b : ℝ) + 1) ≤ η / 2 := by
      have h2 : (1 : ℝ) / ((b : ℝ) + 1) ≤ 1 / (A : ℝ) := by
        field_simp [hApos.ne']
        linarith
      have h3 : (1 : ℝ) / (A : ℝ) ≤ η / 2 := by
        have h4 : (2 : ℝ) ≤ (A : ℝ) * η := by
          have := hA
          rw [div_le_iff₀ hη] at this
          linarith
        field_simp [hApos.ne']
        linarith
      linarith
    have h2 : (1 : ℝ) + 1 / ((b : ℝ) + 1) ≤ (2 : ℝ) ^ η := by
      have h3 : (1 : ℝ) + 1 / ((b : ℝ) + 1) ≤ Real.exp (1 / ((b : ℝ) + 1)) := by
        have := Real.add_one_le_exp (1 / ((b : ℝ) + 1))
        linarith
      have h4 : Real.exp (1 / ((b : ℝ) + 1)) ≤ Real.exp (η / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith
    calc (b : ℝ) + 2 = ((b : ℝ) + 1) * (1 + 1 / ((b : ℝ) + 1)) := by field_simp; ring
      _ ≤ ((b : ℝ) + 1) * (2 : ℝ) ^ η := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2 : ℝ) ^ η * ((b : ℝ) + 1) := by ring
  refine ⟨C, by linarith, ?_⟩
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro ha
    by_cases hle : a ≤ A
    · have h1 : (a : ℝ) + 1 ≤ C := by
        show (a : ℝ) + 1 ≤ (A : ℝ) + 1
        exact_mod_cast Nat.succ_le_succ hle
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (a * η) :=
        one_le_rpow (by norm_num) (by positivity)
      calc (a : ℝ) + 1 ≤ C := h1
        _ = C * 1 := by ring
        _ ≤ C * (2 : ℝ) ^ (a * η) := mul_le_mul_of_nonneg_left h2 (by linarith)
    · push Not at hle
      have ha2 : 2 ≤ a := by omega
      have h1 := hratio (a - 1) (by omega)
      have h2 := ih (a - 1) (by omega) (by omega)
      have hchain : ((a - 1 : ℕ) : ℝ) + 2 ≤
          (2 : ℝ) ^ η * (C * (2 : ℝ) ^ ((a - 1 : ℕ) * η)) :=
        h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      have h9 : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
        have h10 : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel ha
        linarith
      calc (a : ℝ) + 1 = ((a - 1 : ℕ) : ℝ) + 2 := by rw [h9]; ring
        _ ≤ (2 : ℝ) ^ η * (C * (2 : ℝ) ^ ((a - 1 : ℕ) * η)) := hchain
        _ = C * ((2 : ℝ) ^ η * (2 : ℝ) ^ ((a - 1 : ℕ) * η)) := by ring
        _ = C * (2 : ℝ) ^ (η + (a - 1 : ℕ) * η) := by
          rw [← rpow_add (by norm_num : (0 : ℝ) < 2)]
        _ = C * (2 : ℝ) ^ ((a : ℕ) * η) := by
          congr 1
          have h7 : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
            have h8 : ((a - 1 : ℕ) : ℝ) + 1 = (a : ℝ) := by
              exact_mod_cast Nat.sub_add_cancel ha
            linarith
          rw [h7]
          ring

theorem exists_card_divisors_le_rpow (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ((Nat.divisors n).card : ℝ) ≤ C * (n : ℝ) ^ η := by
  obtain ⟨Cη, hC1, hCη⟩ := exists_forall_add_one_le_rpow_two_mul η hη
  let B : ℝ := (2 : ℝ) ^ (1 / η)
  have hBpos : 0 < B := by positivity
  have hBη : B ^ η = 2 := by
    show ((2 : ℝ) ^ (1 / η)) ^ η = 2
    rw [← rpow_mul (le_of_lt (by norm_num : (0 : ℝ) < 2)) (1 / η) η]
    rw [show (1 / η) * η = 1 by field_simp]
    exact rpow_one _
  refine ⟨Cη ^ (⌈B⌉₊ + 1) + 1, by positivity, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  let pf := n.primeFactors
  let pfS := pf.filter (fun (p : ℕ) => (p : ℝ) ≤ B)
  let pfL := pf.filter (fun (p : ℕ) => B < (p : ℝ))
  have hdisj : Disjoint pfS pfL := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨_, h1⟩ := Finset.mem_filter.mp hp1
    obtain ⟨_, h2⟩ := Finset.mem_filter.mp hp2
    linarith
  have hunion : pfS ∪ pfL = pf := by
    apply Finset.ext
    intro p
    constructor
    · intro h
      cases' Finset.mem_union.mp h with h1 h1
      · exact (Finset.mem_filter.mp h1).1
      · exact (Finset.mem_filter.mp h1).1
    · intro hp
      by_cases h : (p : ℝ) ≤ B
      · exact Finset.mem_union_left pfL (Finset.mem_filter.mpr ⟨hp, h⟩)
      · exact Finset.mem_union_right pfS (Finset.mem_filter.mpr ⟨hp, not_le.mp h⟩)
  have hfact : ∀ p ∈ pf, 1 ≤ n.factorization p := by
    intro p hp
    obtain ⟨hpp, hpdvd, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.succ_le_of_lt (Nat.Prime.factorization_pos_of_dvd hpp hn0 hpdvd)
  have hsmall : ∀ p ∈ pfS, ((n.factorization p + 1 : ℕ) : ℝ) ≤
      Cη * (p : ℝ) ^ (n.factorization p * η) := by
    intro p hp
    obtain ⟨hpp, _, _⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1
    have ha : 1 ≤ n.factorization p := hfact p (Finset.mem_filter.mp hp).1
    have h2 : (2 : ℝ) ^ (n.factorization p * η) ≤ (p : ℝ) ^ (n.factorization p * η) :=
      rpow_le_rpow (by norm_num) (Nat.cast_le.mpr (Nat.Prime.two_le hpp)) (by positivity)
    calc ((n.factorization p + 1 : ℕ) : ℝ) = (n.factorization p : ℝ) + 1 := by push_cast; ring
      _ ≤ Cη * (2 : ℝ) ^ (n.factorization p * η) := hCη _ ha
      _ ≤ Cη * (p : ℝ) ^ (n.factorization p * η) :=
        mul_le_mul_of_nonneg_left h2 (by linarith [hC1])
  have hlarge : ∀ p ∈ pfL, ((n.factorization p + 1 : ℕ) : ℝ) ≤
      (p : ℝ) ^ (n.factorization p * η) := by
    intro p hp
    obtain ⟨hpp, hpdvd, _⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1
    have ha : 1 ≤ n.factorization p := hfact p (Finset.mem_filter.mp hp).1
    have hBp : (2 : ℝ) < (p : ℝ) ^ η := by
      have h := (Finset.mem_filter.mp hp).2
      have := rpow_lt_rpow (le_of_lt hBpos) h hη
      rwa [hBη] at this
    have hle2 : n.factorization p + 1 ≤ 2 ^ n.factorization p := succ_le_two_pow' _
    calc ((n.factorization p + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n.factorization p := by
          have h9 : ((n.factorization p + 1 : ℕ) : ℝ) ≤
              ((2 ^ n.factorization p : ℕ) : ℝ) := Nat.cast_le.mpr hle2
          have h10 : ((2 ^ n.factorization p : ℕ) : ℝ) = (2 : ℝ) ^ n.factorization p :=
            by norm_cast
          linarith
      _ ≤ ((p : ℝ) ^ η) ^ n.factorization p :=
        pow_le_pow_left₀ (by norm_num) (le_of_lt hBp) _
      _ = (p : ℝ) ^ (n.factorization p * η) := by
        have h11 : 0 ≤ (p : ℝ) := by positivity
        have h12 : ((p : ℝ) ^ η) ^ (n.factorization p : ℝ) =
            (p : ℝ) ^ (η * n.factorization p) := (rpow_mul h11 η _).symm
        have h13 : η * (n.factorization p : ℝ) = (n.factorization p : ℝ) * η := by ring
        rw [← rpow_natCast, h12, h13]
  have hcard : pfS.card ≤ ⌈B⌉₊ + 1 := by
    have h1 : pfS.card ≤ ⌊B⌋₊ + 1 := by
      have hsub : pfS ⊆ Finset.Icc 1 ⌊B⌋₊ := by
        intro p hp
        obtain ⟨hpm, hple⟩ := Finset.mem_filter.mp hp
        have hpp := (Nat.mem_primeFactors.mp hpm).1
        rw [Finset.mem_Icc]
        exact ⟨Nat.le_trans (by norm_num : (1 : ℕ) ≤ 2) (Nat.Prime.two_le hpp),
          Nat.le_floor hple⟩
      calc pfS.card ≤ (Finset.Icc 1 ⌊B⌋₊).card := Finset.card_le_card hsub
        _ ≤ (Finset.range (⌊B⌋₊ + 1)).card := by
          refine Finset.card_le_card ?_
          intro p hp
          rw [Finset.mem_Icc] at hp
          rw [Finset.mem_range]
          omega
        _ = ⌊B⌋₊ + 1 := Finset.card_range _
    have h2 : ⌊B⌋₊ ≤ ⌈B⌉₊ :=
      Nat.cast_le.mp ((Nat.floor_le (le_of_lt hBpos)).trans (Nat.le_ceil B))
    exact h1.trans (Nat.add_le_add_right h2 1)
  have hprod : ((Nat.divisors n).card : ℝ) = ∏ p ∈ pf, ((n.factorization p + 1 : ℕ) : ℝ) := by
    rw [Nat.card_divisors hn0, Nat.cast_prod]
  rw [hprod]
  calc ∏ p ∈ pf, ((n.factorization p + 1 : ℕ) : ℝ)
      = (∏ p ∈ pfS, ((n.factorization p + 1 : ℕ) : ℝ)) *
          ∏ p ∈ pfL, ((n.factorization p + 1 : ℕ) : ℝ) := by
        rw [← Finset.prod_union hdisj, hunion]
    _ ≤ (∏ p ∈ pfS, Cη * (p : ℝ) ^ (n.factorization p * η)) *
          ∏ p ∈ pfL, (p : ℝ) ^ (n.factorization p * η) := by
        refine (mul_le_mul_of_nonneg_right
            (Finset.prod_le_prod₀ (fun p _ => by positivity) hsmall)
            (Finset.prod_nonneg fun p _ => by positivity)).trans
          (mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod₀ (fun p _ => by positivity) hlarge)
            (Finset.prod_nonneg fun p _ => by positivity))
    _ = (Cη ^ pfS.card * ∏ p ∈ pfS, (p : ℝ) ^ (n.factorization p * η)) *
          ∏ p ∈ pfL, (p : ℝ) ^ (n.factorization p * η) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ = Cη ^ pfS.card * ((∏ p ∈ pfS, (p : ℝ) ^ (n.factorization p * η)) *
          ∏ p ∈ pfL, (p : ℝ) ^ (n.factorization p * η)) := by ring
    _ ≤ Cη ^ (⌈B⌉₊ + 1) * ((∏ p ∈ pfS, (p : ℝ) ^ (n.factorization p * η)) *
          ∏ p ∈ pfL, (p : ℝ) ^ (n.factorization p * η)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC1 hcard) (by positivity)
    _ = Cη ^ (⌈B⌉₊ + 1) * ∏ p ∈ pf, (p : ℝ) ^ (n.factorization p * η) := by
        rw [← Finset.prod_union hdisj, hunion]
    _ = Cη ^ (⌈B⌉₊ + 1) * (∏ p ∈ pf, (p : ℝ) ^ n.factorization p) ^ η := by
        congr 1
        rw [rpow_prod' η (le_of_lt hη) pf _ (fun p _ => by positivity)]
        refine Finset.prod_congr rfl (fun p _ => ?_)
        rw [rpow_mul (by positivity : (0 : ℝ) ≤ (p : ℝ)), rpow_natCast]
    _ = Cη ^ (⌈B⌉₊ + 1) * (n : ℝ) ^ η := by
        congr 1
        have h1 : ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p =
            ↑(∏ p ∈ n.primeFactors, p ^ n.factorization p) := by
          rw [Nat.cast_prod]
          exact Finset.prod_congr rfl (fun p _ => (Nat.cast_pow p _).symm)
        rw [h1, ← Nat.prod_factorization_eq_prod_primeFactors,
          Nat.prod_factorization_pow_eq_self hn0]
    _ ≤ (Cη ^ (⌈B⌉₊ + 1) + 1) * (n : ℝ) ^ η :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-! ## 3. 引理 1：`c₀` 纤维 -/

/-- 单射像的基数界：`f` 在 `s` 上单射且 `s.image f ⊆ t` 则 `#s ≤ #t`。 -/
lemma card_le_of_injOn_image {α β : Type*} [DecidableEq β] (s : Finset α) (t : Finset β)
    (f : α → β) (hinj : Set.InjOn f (↑s)) (hsub : s.image f ⊆ t) : s.card ≤ t.card :=
  calc s.card = (s.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ t.card := Finset.card_le_card hsub

/-- `v = 0` 的纤维：h=0 或 l=0 或 2x+h+l=0，三个方向各 ≤ (2N+1)²。 -/
theorem cCount_zero_le (N : ℕ) : cCount N 0 ≤ 3 * (2 * N + 1) ^ 2 := by
  rw [cCount_eq]
  set s0 : Finset (ℤ × ℤ × ℤ) := (Trip N).filter (fun t => t.2.1 = 0)
  set s1 : Finset (ℤ × ℤ × ℤ) := (Trip N).filter (fun t => t.2.2 = 0)
  set s2 : Finset (ℤ × ℤ × ℤ) := (Trip N).filter (fun t => 2 * t.1 + t.2.1 + t.2.2 = 0)
  have hsub : (Trip N).filter (fun t => vVal t = 0) ⊆ s0 ∪ s1 ∪ s2 := by
    intro t ht
    obtain ⟨ht', hv⟩ := Finset.mem_filter.mp ht
    have hzero : t.2.1 = 0 ∨ t.2.2 = 0 ∨ 2 * t.1 + t.2.1 + t.2.2 = 0 := by
      simp only [vVal] at hv
      rcases mul_eq_zero.mp hv with hprod | hs
      · rcases mul_eq_zero.mp hprod with h3 | hh
        · rcases mul_eq_zero.mp h3 with hthree | h1
          · norm_num at hthree
          · exact Or.inl h1
        · exact Or.inr (Or.inl hh)
      · exact Or.inr (Or.inr hs)
    simp only [s0, s1, s2, Finset.mem_filter, Finset.mem_union]
    rcases hzero with h | h | h
    · exact Or.inl (Or.inl ⟨ht', h⟩)
    · exact Or.inl (Or.inr ⟨ht', h⟩)
    · exact Or.inr ⟨ht', h⟩
  have hc0 : s0.card ≤ (2 * N + 1) ^ 2 := by
    have hinj : Set.InjOn (fun t : ℤ × ℤ × ℤ => (t.1, t.2.2)) (↑s0) := by
      intro t ht u hu heq
      obtain ⟨_, h0t⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
      obtain ⟨_, h0u⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hu)
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp heq
      exact Prod.ext h1 (Prod.ext (h0t.trans h0u.symm) h2)
    have himg : s0.image (fun t : ℤ × ℤ × ℤ => (t.1, t.2.2)) ⊆ H N ×ˢ H N := by
      intro p hp
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨ht', _⟩ := Finset.mem_filter.mp ht
      obtain ⟨_, hxN, _, _, hl1, hlN, _, _, _, _, _, _⟩ :=
        (mem_T N t.1 t.2.1 t.2.2).mp ht'
      rw [H]
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hxN⟩,
        Finset.mem_Icc.mpr ⟨hl1, hlN⟩⟩
    calc s0.card ≤ (H N ×ˢ H N).card := card_le_of_injOn_image _ _ _ hinj himg
      _ = (H N).card * (H N).card := Finset.card_product _ _
      _ = (2 * N + 1) * (2 * N + 1) := by rw [card_H]
      _ = (2 * N + 1) ^ 2 := by ring
  have hc1 : s1.card ≤ (2 * N + 1) ^ 2 := by
    have hinj : Set.InjOn (fun t : ℤ × ℤ × ℤ => (t.1, t.2.1)) (↑s1) := by
      intro t ht u hu heq
      obtain ⟨_, h0t⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ht)
      obtain ⟨_, h0u⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hu)
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp heq
      exact Prod.ext h1 (Prod.ext h2 (h0t.trans h0u.symm))
    have himg : s1.image (fun t : ℤ × ℤ × ℤ => (t.1, t.2.1)) ⊆ H N ×ˢ H N := by
      intro p hp
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨ht', _⟩ := Finset.mem_filter.mp ht
      obtain ⟨_, hxN, hh1, hhN, _, _, _, _, _, _, _, _⟩ :=
        (mem_T N t.1 t.2.1 t.2.2).mp ht'
      rw [H]
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hxN⟩,
        Finset.mem_Icc.mpr ⟨hh1, hhN⟩⟩
    calc s1.card ≤ (H N ×ˢ H N).card := card_le_of_injOn_image _ _ _ hinj himg
      _ = (H N).card * (H N).card := Finset.card_product _ _
      _ = (2 * N + 1) * (2 * N + 1) := by rw [card_H]
      _ = (2 * N + 1) ^ 2 := by ring
  have hc2 : s2.card ≤ (2 * N + 1) ^ 2 := by
    have hinj : Set.InjOn (fun t : ℤ × ℤ × ℤ => (t.2.1, t.2.2)) (↑s2) := by
      intro t ht u hu heq
      have h0t : 2 * t.1 + t.2.1 + t.2.2 = 0 :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp ht)).2
      have h0u : 2 * u.1 + u.2.1 + u.2.2 = 0 :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
      obtain ⟨h1, h2⟩ : t.2.1 = u.2.1 ∧ t.2.2 = u.2.2 := Prod.ext_iff.mp heq
      refine Prod.ext ?_ (Prod.ext h1 h2)
      omega
    have himg : s2.image (fun t : ℤ × ℤ × ℤ => (t.2.1, t.2.2)) ⊆ H N ×ˢ H N := by
      intro p hp
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨ht', _⟩ := Finset.mem_filter.mp ht
      obtain ⟨_, _, hh1, hhN, hl1, hlN, _, _, _, _, _, _⟩ :=
        (mem_T N t.1 t.2.1 t.2.2).mp ht'
      rw [H]
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hh1, hhN⟩,
        Finset.mem_Icc.mpr ⟨hl1, hlN⟩⟩
    calc s2.card ≤ (H N ×ˢ H N).card := card_le_of_injOn_image _ _ _ hinj himg
      _ = (H N).card * (H N).card := Finset.card_product _ _
      _ = (2 * N + 1) * (2 * N + 1) := by rw [card_H]
      _ = (2 * N + 1) ^ 2 := by ring
  calc ((Trip N).filter (fun t => vVal t = 0)).card ≤ (s0 ∪ s1 ∪ s2).card :=
      Finset.card_le_card hsub
    _ ≤ (s0 ∪ s1).card + s2.card := Finset.card_union_le _ _
    _ ≤ (s0.card + s1.card) + s2.card :=
        Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ ((2 * N + 1) ^ 2 + (2 * N + 1) ^ 2) + (2 * N + 1) ^ 2 :=
        Nat.add_le_add (Nat.add_le_add hc0 hc1) hc2
    _ = 3 * (2 * N + 1) ^ 2 := by ring

/-! ## 4. 引理 2：`v ≠ 0` 的纤维 -/

/-- 若 `(h,l) ↦ (|h|,|l|)` 在 `s` 上单射且 `|h|,|l| ∈ D`，则 `#s ≤ #D²`。 -/
lemma card_natAbs_le_sq (s : Finset (ℤ × ℤ)) (D : Finset ℕ)
    (hmem : ∀ p ∈ s, p.1.natAbs ∈ D ∧ p.2.natAbs ∈ D)
    (hsign : ∀ p ∈ s, ∀ q ∈ s, p.1.natAbs = q.1.natAbs → p.2.natAbs = q.2.natAbs → p = q) :
    s.card ≤ D.card ^ 2 := by
  have hsub : s.image (fun p : ℤ × ℤ => (p.1.natAbs, p.2.natAbs)) ⊆ D ×ˢ D := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨h1, h2⟩ := hmem p hp
    exact Finset.mem_product.mpr ⟨h1, h2⟩
  have hinj : Set.InjOn (fun p : ℤ × ℤ => (p.1.natAbs, p.2.natAbs)) (↑s) := by
    intro p hp q hq heq
    obtain ⟨e1, e2⟩ := Prod.ext_iff.mp heq
    exact hsign p (Finset.mem_coe.mp hp) q (Finset.mem_coe.mp hq) e1 e2
  calc s.card = (s.image (fun p : ℤ × ℤ => (p.1.natAbs, p.2.natAbs))).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ (D ×ˢ D).card := Finset.card_le_card hsub
    _ = D.card * D.card := Finset.card_product _ _
    _ = D.card ^ 2 := by rw [pow_two]

/-- `(h,l) ∈ [−N,N]²`，`h·l ∣ m`（`m ≠ 0`，`h·l ≠ 0`）的对数 ≤ `4·τ(|m|)²`。 -/
lemma card_pairs_dvd_le (N : ℕ) (m : ℤ) (hm0 : m ≠ 0) :
    ((H N ×ˢ H N).filter (fun p : ℤ × ℤ => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 * p.2 ∣ m)).card
      ≤ 4 * (Nat.divisors m.natAbs).card ^ 2 := by
  set s : Finset (ℤ × ℤ) := (H N ×ˢ H N).filter
      (fun p : ℤ × ℤ => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 * p.2 ∣ m)
  set D := Nat.divisors m.natAbs
  set f1 : Finset (ℤ × ℤ) := s.filter (fun p : ℤ × ℤ => 0 < p.1 ∧ 0 < p.2)
  set f2 : Finset (ℤ × ℤ) := s.filter (fun p : ℤ × ℤ => 0 < p.1 ∧ p.2 < 0)
  set f3 : Finset (ℤ × ℤ) := s.filter (fun p : ℤ × ℤ => p.1 < 0 ∧ 0 < p.2)
  set f4 : Finset (ℤ × ℤ) := s.filter (fun p : ℤ × ℤ => p.1 < 0 ∧ p.2 < 0)
  have hmem : ∀ p ∈ s, p.1.natAbs ∈ D ∧ p.2.natAbs ∈ D := by
    intro p hp
    obtain ⟨_, _, _, hdvd⟩ := Finset.mem_filter.mp hp
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr ⟨p.2 * k, ?_⟩,
        Int.natAbs_ne_zero.mpr hm0⟩,
      Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr ⟨p.1 * k, ?_⟩,
        Int.natAbs_ne_zero.mpr hm0⟩⟩
    · rw [hk]
      ring
    · rw [hk]
      ring
  have hsub : s ⊆ f1 ∪ f2 ∪ f3 ∪ f4 := by
    intro p hp
    obtain ⟨_, hnz1, hnz2, _⟩ := Finset.mem_filter.mp hp
    have hcase : (0 < p.1 ∧ 0 < p.2) ∨ (0 < p.1 ∧ p.2 < 0) ∨ (p.1 < 0 ∧ 0 < p.2) ∨
        (p.1 < 0 ∧ p.2 < 0) := by
      rcases lt_trichotomy p.1 0 with h1 | h1 | h1
      · rcases lt_trichotomy p.2 0 with h2 | h2 | h2
        · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
        · exact absurd h2 (by omega)
        · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
      · exact absurd h1 (by omega)
      · rcases lt_trichotomy p.2 0 with h2 | h2 | h2
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact absurd h2 (by omega)
        · exact Or.inl ⟨h1, h2⟩
    simp only [f1, f2, f3, f4, Finset.mem_filter, Finset.mem_union]
    rcases hcase with hc | hc | hc | hc
    · exact Or.inl (Or.inl (Or.inl ⟨hp, hc⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hp, hc⟩))
    · exact Or.inl (Or.inr ⟨hp, hc⟩)
    · exact Or.inr ⟨hp, hc⟩
  have hpp : (s.filter (fun p : ℤ × ℤ => 0 < p.1 ∧ 0 < p.2)).card ≤ D.card ^ 2 :=
    card_natAbs_le_sq _ _ (fun p hp => hmem p (Finset.mem_filter.mp hp).1)
      (by
        intro p hp q hq e1 e2
        obtain ⟨_, hp1, hp2⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, hq1, hq2⟩ := Finset.mem_filter.mp hq
        refine Prod.ext ?_ ?_
        · omega
        · omega)
  have hpn : (s.filter (fun p : ℤ × ℤ => 0 < p.1 ∧ p.2 < 0)).card ≤ D.card ^ 2 :=
    card_natAbs_le_sq _ _ (fun p hp => hmem p (Finset.mem_filter.mp hp).1)
      (by
        intro p hp q hq e1 e2
        obtain ⟨_, hp1, hp2⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, hq1, hq2⟩ := Finset.mem_filter.mp hq
        refine Prod.ext ?_ ?_
        · omega
        · omega)
  have hnp : (s.filter (fun p : ℤ × ℤ => p.1 < 0 ∧ 0 < p.2)).card ≤ D.card ^ 2 :=
    card_natAbs_le_sq _ _ (fun p hp => hmem p (Finset.mem_filter.mp hp).1)
      (by
        intro p hp q hq e1 e2
        obtain ⟨_, hp1, hp2⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, hq1, hq2⟩ := Finset.mem_filter.mp hq
        refine Prod.ext ?_ ?_
        · omega
        · omega)
  have hnn : (s.filter (fun p : ℤ × ℤ => p.1 < 0 ∧ p.2 < 0)).card ≤ D.card ^ 2 :=
    card_natAbs_le_sq _ _ (fun p hp => hmem p (Finset.mem_filter.mp hp).1)
      (by
        intro p hp q hq e1 e2
        obtain ⟨_, hp1, hp2⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, hq1, hq2⟩ := Finset.mem_filter.mp hq
        refine Prod.ext ?_ ?_
        · omega
        · omega)
  have hU : (f1 ∪ f2 ∪ f3 ∪ f4).card ≤ (f1.card + f2.card + f3.card) + f4.card := by
    have h1 := Finset.card_union_le (f1 ∪ f2 ∪ f3) f4
    have h2 := Finset.card_union_le (f1 ∪ f2) f3
    have h3 := Finset.card_union_le f1 f2
    omega
  calc s.card ≤ (f1 ∪ f2 ∪ f3 ∪ f4).card := Finset.card_le_card hsub
    _ ≤ (f1.card + f2.card + f3.card) + f4.card := hU
    _ ≤ ((D.card ^ 2 + D.card ^ 2) + D.card ^ 2) + D.card ^ 2 :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hpp hpn) hnp) hnn
    _ = 4 * D.card ^ 2 := by ring

/-- `v ≠ 0` 时 `(x,h,l) ↦ (h,l)` 把 `vVal = v` 纤维单射地压到 `(h,l) : h·l ∣ m` 对集。 -/
lemma cCount_fiber_le_card_pairs (N : ℕ) (v m : ℤ) (_hv : v ≠ 0) (hv3 : v = 3 * m)
    (hm0 : m ≠ 0) :
    ((Trip N).filter (fun t => vVal t = v)).card ≤
      ((H N ×ˢ H N).filter (fun p : ℤ × ℤ => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 * p.2 ∣ m)).card := by
  set s := (Trip N).filter (fun t => vVal t = v)
  set P : Finset (ℤ × ℤ) := (H N ×ˢ H N).filter
      (fun p : ℤ × ℤ => p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 * p.2 ∣ m) with hP
  refine (card_le_of_injOn_image _ _ (fun t : ℤ × ℤ × ℤ => (t.2.1, t.2.2)) ?_ ?_)
  · intro t ht u hu heq
    obtain ⟨hbox, hvt⟩ := Finset.mem_filter.mp ht
    obtain ⟨_, hvu⟩ := Finset.mem_filter.mp hu
    obtain ⟨hh, hl⟩ := Prod.ext_iff.mp heq
    simp only [vVal] at hvt hvu
    have hne1 : t.2.1 ≠ 0 := by
      intro h
      rw [h] at hvt
      simp at hvt
      omega
    have hne2 : t.2.2 ≠ 0 := by
      intro h
      rw [h] at hvt
      simp at hvt
      omega
    have h1 : (3 : ℤ) * t.2.1 * t.2.2 * (2 * t.1 + t.2.1 + t.2.2) = v := hvt
    have h2 : (3 : ℤ) * u.2.1 * u.2.2 * (2 * u.1 + u.2.1 + u.2.2) = v := hvu
    rw [← hh, ← hl] at h2
    have hcancel : 2 * t.1 + t.2.1 + t.2.2 = 2 * u.1 + t.2.1 + t.2.2 :=
      mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (3 : ℤ) ≠ 0) hne1) hne2)
        (h1.trans h2.symm)
    have hx : t.1 = u.1 := by omega
    exact Prod.ext hx (Prod.ext hh hl)
  · intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hbox, hvt⟩ := Finset.mem_filter.mp ht
    obtain ⟨_, _, hh1, hhN, hl1, hlN, _, _, _, _, _, _⟩ :=
      (mem_T N t.1 t.2.1 t.2.2).mp hbox
    simp only [vVal] at hvt
    have hne1 : t.2.1 ≠ 0 := by
      intro h
      rw [h] at hvt
      simp at hvt
      omega
    have hne2 : t.2.2 ≠ 0 := by
      intro h
      rw [h] at hvt
      simp at hvt
      omega
    have hmeq : m = t.2.1 * t.2.2 * (2 * t.1 + t.2.1 + t.2.2) := by
      apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by norm_num)
      rw [← hv3, ← hvt]
      ring
    rw [hP]
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, hne1, hne2,
      ⟨2 * t.1 + t.2.1 + t.2.2, hmeq⟩⟩
    · rw [H]
      exact Finset.mem_Icc.mpr ⟨hh1, hhN⟩
    · rw [H]
      exact Finset.mem_Icc.mpr ⟨hl1, hlN⟩

/-- v ≠ 0 的纤维：给定 v，x 被 (h,l) 唯一决定，故只需数 hl | (v/3) 的 (h,l) 对。 -/
theorem exists_cCount_le_rpow (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (v : ℤ), v ≠ 0 → (cCount N v : ℝ) ≤ C * (N : ℝ) ^ η := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_card_divisors_le_rpow (η / 6) (by linarith)
  refine ⟨4 * C₀ ^ 2 * (12 : ℝ) ^ (η / 3) + 1, by positivity, fun N v hv => ?_⟩
  rw [cCount_eq]
  by_cases hne : (Trip N).filter (fun t => vVal t = v) = ∅
  · rw [hne, Finset.card_empty, Nat.cast_zero]
    positivity
  · obtain ⟨t₀, htb, ht₀⟩ : ∃ t, t ∈ Trip N ∧ vVal t = v := by
      obtain ⟨t, ht⟩ : ∃ t, t ∈ (Trip N).filter (fun t => vVal t = v) :=
        Finset.nonempty_iff_ne_empty.mpr hne
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp ht
      exact ⟨t, h1, h2⟩
    set m : ℤ := t₀.2.1 * t₀.2.2 * (2 * t₀.1 + t₀.2.1 + t₀.2.2) with hm
    have hv3 : v = 3 * m := ht₀.symm.trans (by simp only [vVal, hm]; ring)
    have hm0 : m ≠ 0 := by
      intro h
      rw [hv3, h, mul_zero] at hv
      exact hv rfl
    have hmb : (m.natAbs : ℝ) ≤ 12 * (N : ℝ) ^ 3 := by
      have hmem := vVal_bound N t₀ htb
      rw [V, Finset.mem_Icc] at hmem
      have hval : vVal t₀ = 3 * m := hv3 ▸ ht₀
      rw [hval] at hmem
      have habs : |(3 : ℤ) * m| ≤ 12 * (N : ℤ) ^ 3 := abs_le.mpr hmem
      have h1 : ((3 * m).natAbs : ℤ) ≤ 12 * (N : ℤ) ^ 3 := by
        rwa [Int.abs_eq_natAbs] at habs
      have h4 : (3 * m).natAbs = 3 * m.natAbs := by
        rw [Int.natAbs_mul]
        norm_num
      have h3 : (m.natAbs : ℤ) ≤ (3 * m).natAbs := by
        rw [h4]
        exact_mod_cast Nat.le_mul_of_pos_left m.natAbs (by norm_num : (0 : ℕ) < 3)
      exact_mod_cast h3.trans h1
    have htau : ((Nat.divisors m.natAbs).card : ℝ) ≤ C₀ * (m.natAbs : ℝ) ^ (η / 6) :=
      hC₀ m.natAbs (by
        have : m.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hm0
        omega)
    have hcard : ((Trip N).filter (fun t => vVal t = v)).card ≤
        4 * (Nat.divisors m.natAbs).card ^ 2 :=
      Nat.le_trans (cCount_fiber_le_card_pairs N v m hv hv3 hm0)
        (card_pairs_dvd_le N m hm0)
    have hsq : ((m.natAbs : ℝ) ^ (η / 6)) ^ 2 = (m.natAbs : ℝ) ^ (η / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        show (η / 6) * (↑(2 : ℕ) : ℝ) = η / 3 by push_cast; ring]
    have hfinal : (4 * (Nat.divisors m.natAbs).card ^ 2 : ℝ)
        ≤ (4 * C₀ ^ 2 * (12 : ℝ) ^ (η / 3)) * (N : ℝ) ^ η := by
      calc (4 * (Nat.divisors m.natAbs).card ^ 2 : ℝ)
          = 4 * ((Nat.divisors m.natAbs).card : ℝ) ^ 2 := by norm_cast
        _ ≤ 4 * (C₀ * (m.natAbs : ℝ) ^ (η / 6)) ^ 2 := by gcongr
        _ = 4 * C₀ ^ 2 * ((m.natAbs : ℝ) ^ (η / 6)) ^ 2 := by ring
        _ = 4 * C₀ ^ 2 * (m.natAbs : ℝ) ^ (η / 3) := by rw [hsq]
        _ ≤ 4 * C₀ ^ 2 * (12 * (N : ℝ) ^ 3) ^ (η / 3) := by
            gcongr
        _ = 4 * C₀ ^ 2 * ((12 : ℝ) ^ (η / 3) * (N : ℝ) ^ η) := by
            rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 12) (by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 3)]
            congr 1
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N),
              show (↑(3 : ℕ) : ℝ) * (η / 3) = η by push_cast; ring]
        _ = (4 * C₀ ^ 2 * (12 : ℝ) ^ (η / 3)) * (N : ℝ) ^ η := by ring
    calc ((Trip N).filter (fun t => vVal t = v)).card
        ≤ (4 * (Nat.divisors m.natAbs).card ^ 2 : ℝ) := by exact_mod_cast hcard
      _ ≤ (4 * C₀ ^ 2 * (12 : ℝ) ^ (η / 3)) * (N : ℝ) ^ η := hfinal
      _ ≤ (4 * C₀ ^ 2 * (12 : ℝ) ^ (η / 3) + 1) * (N : ℝ) ^ η :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)


lemma continuous_E : Continuous E := by
  have h : E = fun t : ℝ => Complex.exp (2 * Real.pi * Complex.I * t) := by
    funext t
    rw [E_def]
  rw [h]
  fun_prop

lemma continuous_E_mul (c : ℝ) : Continuous (fun t : ℝ => E (c * t)) :=
  continuous_E.comp (continuous_const.mul continuous_id)

/-- Single-frequency orthogonality: `∫₀¹ exp(2πi k t) dt = 1` for `k = 0` and
`0` otherwise. -/
lemma integral_exp_int_two_pi (k : ℤ) :
    (∫ t in (0 : ℝ)..1, Complex.exp ((2 * ↑Real.pi * Complex.I * (k : ℂ)) * t)) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · rw [show (if k = 0 then (1 : ℂ) else 0) = 0 from (by simp [hk])]
    have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    have hpi : (↑Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hc : (2 * ↑Real.pi * Complex.I * (k : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hpi) Complex.I_ne_zero) hkC
    rw [integral_exp_mul_complex hc]
    have h_exp : Complex.exp (2 * ↑Real.pi * Complex.I * (k : ℂ)) = 1 := by
      have hcomm : 2 * ↑Real.pi * Complex.I * (k : ℂ) =
          (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by ring
      rw [hcomm, Complex.exp_int_mul_two_pi_mul_I]
    simp [h_exp]

/-- Single-frequency orthogonality in the phase-character form. -/
lemma fourier_mode (m : ℤ) :
    (∫ t in (0 : ℝ)..1, E ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  have h : ∀ t : ℝ, E ((m : ℝ) * t) =
      Complex.exp ((2 * ↑Real.pi * Complex.I * (m : ℂ)) * t) := by
    intro t
    rw [E_def]
    congr 1
    push_cast
    ring
  simp_rw [h]
  exact integral_exp_int_two_pi m

/-- Pointwise: `‖S(t)‖⁴ = ‖∑ p ∈ A², E ((p.1³ + p.2³) t)‖²`. -/
lemma fourth_moment_point (A : Finset ℤ) (t : ℝ) :
    ‖goldbachSum (fun n : ℤ => n ^ 3) A t‖ ^ 4 =
      ‖∑ p ∈ A ×ˢ A, E (((p.1 ^ 3 + p.2 ^ 3 : ℤ) : ℝ) * t)‖ ^ 2 := by
  have h4 (z : ℂ) : ‖z‖ ^ 4 = (‖z‖ * ‖z‖) ^ 2 := by ring
  simp only [goldbachSum]
  rw [h4, ← norm_mul, Finset.sum_mul_sum, Finset.sum_product]
  refine congrArg (fun w : ℂ => ‖w‖ ^ 2)
    (Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_)))
  show E (↑(i ^ 3) * t) * E (↑(j ^ 3) * t) = E (↑(i ^ 3 + j ^ 3) * t)
  rw [← phase_add]
  congr 1
  push_cast
  ring

/-- `u³ − v³ = (u − v)(u² + uv + v²)`. -/
theorem cubic_diff_factor (u v : ℤ) :
    u ^ 3 - v ^ 3 = (u - v) * (u ^ 2 + u * v + v ^ 2) := by ring

/-- `u² + uv + v² ≥ 0`. -/
lemma E_nonneg (u v : ℤ) : 0 ≤ u ^ 2 + u * v + v ^ 2 := by
  nlinarith [sq_nonneg (u + v), sq_nonneg u, sq_nonneg v]

/-- `u² + uv + v² = 0` forces `u = v = 0`. -/
lemma E_eq_zero (u v : ℤ) (h : u ^ 2 + u * v + v ^ 2 = 0) : u = 0 ∧ v = 0 := by
  have h2 : (u + v) ^ 2 + u ^ 2 + v ^ 2 = 2 * (u ^ 2 + u * v + v ^ 2) := by ring
  rw [h] at h2
  have hz : (u + v) ^ 2 + u ^ 2 + v ^ 2 = 0 := by linarith
  constructor <;> nlinarith [sq_nonneg (u + v), sq_nonneg u, sq_nonneg v, hz]

/-- If two solutions of `u³ − v³ = D` have opposite differences `u' − v' = −(u − v)`,
then `D = 0`.  (The `E` factors would be simultaneously nonpositive and nonnegative.) -/
lemma cubic_neg_d (D : ℤ) (hD : D ≠ 0) {u v u' v' : ℤ}
    (h : u ^ 3 - v ^ 3 = D) (h' : u' ^ 3 - v' ^ 3 = D) (hdd : u' - v' = -(u - v)) : False := by
  set d := u - v with hddef
  set E := u ^ 2 + u * v + v ^ 2
  set E' := u' ^ 2 + u' * v' + v' ^ 2
  have hEd : D = d * E := by rw [← h]; exact cubic_diff_factor u v
  have hE'd : D = (u' - v') * E' := by rw [← h']; exact cubic_diff_factor u' v'
  have hd0 : d ≠ 0 := by
    intro h0
    apply hD
    rw [hEd, h0]
    ring
  have h2 : d * E' = -D := by rw [hE'd, hdd]; ring
  have hsum : d * E + d * E' = 0 := by rw [← hEd, h2]; ring
  have hEE : E + E' = 0 := by
    have hz : d * (E + E') = 0 := by
      rw [mul_add]
      exact hsum
    rcases mul_eq_zero.mp hz with hz1 | hz2
    · exact absurd hz1 hd0
    · exact hz2
  have hE0 : E = 0 := by nlinarith [E_nonneg u v, E_nonneg u' v', hEE]
  obtain ⟨ru, rv⟩ := E_eq_zero u v hE0
  exact hD (by rw [← h, ru, rv]; ring)

/-- Two solutions of `u³ − v³ = D` (`D ≠ 0`) with the same difference `u − v = u' − v'`
are equal or exchanged by the involution `(u, v) = (−v', −u')`. -/
lemma cubic_same_d (D : ℤ) (hD : D ≠ 0) {u v u' v' : ℤ}
    (hdd : u - v = u' - v') (h : u ^ 3 - v ^ 3 = D) (h' : u' ^ 3 - v' ^ 3 = D) :
    (u = u' ∧ v = v') ∨ (u = -v' ∧ v = -u') := by
  set d := u - v with hddef
  set E := u ^ 2 + u * v + v ^ 2
  set E' := u' ^ 2 + u' * v' + v' ^ 2
  have hEd : D = d * E := by rw [← h]; exact cubic_diff_factor u v
  have hE'd : D = (u' - v') * E' := by rw [← h']; exact cubic_diff_factor u' v'
  have hd0 : d ≠ 0 := by
    intro h0
    apply hD
    rw [hEd, h0]
    ring
  have h2 : d * E = d * E' := (hEd.symm.trans hE'd).trans (by rw [← hdd])
  have hEE : E = E' := by
    have hz : d * (E - E') = 0 := by rw [mul_sub, h2, sub_self]
    rcases mul_eq_zero.mp hz with hz1 | hz2
    · exact absurd hz1 hd0
    · linarith
  have hud : u = v + d := by omega
  have hud' : u' = v' + d := by omega
  have hEq : E = 3 * v ^ 2 + 3 * v * d + d ^ 2 := by
    rw [show E = u ^ 2 + u * v + v ^ 2 from rfl, hud]; ring
  have hEq' : E' = 3 * v' ^ 2 + 3 * v' * d + d ^ 2 := by
    rw [show E' = u' ^ 2 + u' * v' + v' ^ 2 from rfl, hud']; ring
  have h_eq : 3 * v ^ 2 + 3 * v * d + d ^ 2 = 3 * v' ^ 2 + 3 * v' * d + d ^ 2 := by
    rw [← hEq, ← hEq']; exact hEE
  have h3 : 3 * ((v - v') * (v + v' + d)) = 0 := by
    have h4 : 3 * ((v - v') * (v + v' + d)) =
        (3 * v ^ 2 + 3 * v * d + d ^ 2) - (3 * v' ^ 2 + 3 * v' * d + d ^ 2) := by ring
    rw [h4, h_eq, sub_self]
  have h2' : (v - v') * (v + v' + d) = 0 := by
    rcases mul_eq_zero.mp h3 with h31 | h32
    · omega
    · exact h32
  rcases mul_eq_zero.mp h2' with hvv | hsum
  · exact Or.inl ⟨by omega, by omega⟩
  · right
    have : u + v' = 0 := by omega
    exact ⟨by omega, by omega⟩

/-- Injectivity core: two **nonnegative** solutions of `u³ − v³ = D` (`D ≠ 0`)
with `|u − v| = |u' − v'|` coincide. -/
theorem cubic_inj (D : ℤ) (hD : D ≠ 0) {u v u' v' : ℤ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : 0 ≤ u') (hv' : 0 ≤ v')
    (h : u ^ 3 - v ^ 3 = D) (h' : u' ^ 3 - v' ^ 3 = D)
    (hd : (u - v).natAbs = (u' - v').natAbs) : u = u' ∧ v = v' := by
  have hsign : u' - v' = u - v ∨ u' - v' = -(u - v) := by omega
  rcases hsign with hdd | hdd
  · rcases cubic_same_d D hD hdd.symm h h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
    · -- partner case is impossible with all variables nonnegative unless `D = 0`
      exfalso
      apply hD
      have hu0 : u = 0 := by linarith [h1, hv']
      have hv0 : v = 0 := by linarith [h2, hu']
      rw [← h, hu0, hv0]
      ring
  · exfalso
    exact cubic_neg_d D hD h h' hdd

/-- **Counting lemma (`[1,N]²` box).**  The number of integer pairs `1 ≤ u, v ≤ N`
with `u³ − v³ = D` is at most the number of divisors of `|D|`. -/
theorem cubic_diff_solutions_le_divisors (D : ℤ) (hD : D ≠ 0) (N : ℕ) :
    ((Icc (1 : ℤ) (N : ℤ) ×ˢ Icc (1 : ℤ) (N : ℤ)).filter
        (fun p : ℤ × ℤ => p.1 ^ 3 - p.2 ^ 3 = D)).card ≤ (Nat.divisors D.natAbs).card := by
  set s := (Icc (1 : ℤ) (N : ℤ) ×ˢ Icc (1 : ℤ) (N : ℤ)).filter
      (fun p : ℤ × ℤ => p.1 ^ 3 - p.2 ^ 3 = D) with hs
  have hsub : s.image (fun p : ℤ × ℤ => (p.1 - p.2).natAbs) ⊆ Nat.divisors D.natAbs := by
    intro x hx
    rw [mem_image] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    rw [mem_filter] at hp
    obtain ⟨hpin, hpeq⟩ := hp
    rw [Nat.mem_divisors]
    refine ⟨Int.natAbs_dvd_natAbs.mpr ⟨p.2 ^ 2 + p.1 * p.2 + p.1 ^ 2, ?_⟩,
      Int.natAbs_ne_zero.mpr hD⟩
    rw [← hpeq]
    ring
  have hinj : Set.InjOn (fun p : ℤ × ℤ => (p.1 - p.2).natAbs) (↑s) := by
    intro p hp q hq heq
    rw [Finset.mem_coe, mem_filter] at hp hq
    obtain ⟨hpin, hpeq⟩ := hp
    obtain ⟨hqin, hpeq'⟩ := hq
    obtain ⟨hpu, hpv⟩ := mem_product.mp hpin
    obtain ⟨hqu, hqv⟩ := mem_product.mp hqin
    obtain ⟨hu1, _⟩ := mem_Icc.mp hpu
    obtain ⟨hv1, _⟩ := mem_Icc.mp hpv
    obtain ⟨hu'1, _⟩ := mem_Icc.mp hqu
    obtain ⟨hv'1, _⟩ := mem_Icc.mp hqv
    obtain ⟨h1, h2⟩ :=
      cubic_inj D hD (by linarith) (by linarith) (by linarith) (by linarith) hpeq hpeq' heq
    exact Prod.ext h1 h2
  calc s.card = (s.image (fun p : ℤ × ℤ => (p.1 - p.2).natAbs)).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Nat.divisors D.natAbs).card := Finset.card_le_card hsub

/-! ## Part 4: the counting chain for the collision set -/

/-- Cubing is injective on integers `≥ 1`. -/
lemma cube_inj (x y : ℤ) (hx : 1 ≤ x) (hy : 1 ≤ y) (h : x ^ 3 = y ^ 3) : x = y := by
  have hfac : (x - y) * (x ^ 2 + x * y + y ^ 2) = 0 := by
    have h3 : (x - y) * (x ^ 2 + x * y + y ^ 2) = x ^ 3 - y ^ 3 := by ring
    rw [h3, h, sub_self]
  have hx2 : 1 ≤ x * x := by
    have h : x ≤ x * x := by
      simpa [mul_one] using mul_le_mul_of_nonneg_left hx (by omega : (0 : ℤ) ≤ x)
    exact le_trans hx h
  have hy2 : 1 ≤ y * y := by
    have h : y ≤ y * y := by
      simpa [mul_one] using mul_le_mul_of_nonneg_left hy (by omega : (0 : ℤ) ≤ y)
    exact le_trans hy h
  have hxy : 0 ≤ x * y := mul_nonneg (by omega : (0 : ℤ) ≤ x) (by omega : (0 : ℤ) ≤ y)
  rcases mul_eq_zero.mp hfac with h1 | h2
  · omega
  · rw [pow_two x, pow_two y] at h2
    linarith

/-- The diagonal part of `A ×ˢ A` has `|A|` elements. -/
lemma card_diag (A : Finset ℤ) :
    ((A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 = p.2)).card = A.card := by
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  · intro p hp q hq h
    have hxy := (Finset.mem_filter.mp hp).2
    have hyx := (Finset.mem_filter.mp hq).2
    exact Prod.ext h (hxy.symm.trans (h.trans hyx))
  · intro a ha
    refine ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha⟩, rfl⟩, rfl⟩

/-- The involution `((y₁,y₂),(z₁,z₂)) ↦ ((y₁,z₁),(z₂,y₂))` turns the sum condition
`y₁³ + y₂³ = z₁³ + z₂³` into the difference condition `z₂³ − y₂³ = z₁³ − y₁³`. -/
lemma card_flip_delta (A : Finset ℤ) :
    (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
        (fun q : (ℤ × ℤ) × (ℤ × ℤ) =>
          q.1.1 ^ 3 + q.1.2 ^ 3 = q.2.1 ^ 3 + q.2.2 ^ 3)).card =
      (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
        (fun q : (ℤ × ℤ) × (ℤ × ℤ) =>
          q.2.1 ^ 3 - q.2.2 ^ 3 = q.1.1 ^ 3 - q.1.2 ^ 3)).card := by
  refine Finset.card_bij (fun q _ => ((q.1.1, q.2.1), (q.2.2, q.1.2))) ?_ ?_ ?_
  · intro q hq
    have hcond := (Finset.mem_filter.mp hq).2
    have p12 := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
    have p1 := Finset.mem_product.mp p12.1
    have p2 := Finset.mem_product.mp p12.2
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨p1.1, p2.1⟩,
          Finset.mem_product.mpr ⟨p2.2, p1.2⟩⟩, ?_⟩
    dsimp only
    omega
  · intro q _ r _ hqr
    have h1 := congrArg (fun z : (ℤ × ℤ) × (ℤ × ℤ) => z.1.1) hqr
    have h2 := congrArg (fun z : (ℤ × ℤ) × (ℤ × ℤ) => z.1.2) hqr
    have h3 := congrArg (fun z : (ℤ × ℤ) × (ℤ × ℤ) => z.2.1) hqr
    have h4 := congrArg (fun z : (ℤ × ℤ) × (ℤ × ℤ) => z.2.2) hqr
    dsimp only at h1 h2 h3 h4
    exact Prod.ext (Prod.ext h1 h4) (Prod.ext h2 h3)
  · intro r hr
    have hcond := (Finset.mem_filter.mp hr).2
    have p12 := Finset.mem_product.mp (Finset.mem_filter.mp hr).1
    have p1 := Finset.mem_product.mp p12.1
    have p2 := Finset.mem_product.mp p12.2
    refine ⟨((r.1.1, r.2.2), (r.1.2, r.2.1)), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨p1.1, p2.2⟩,
          Finset.mem_product.mpr ⟨p1.2, p2.1⟩⟩, ?_⟩, rfl⟩
    dsimp only
    omega

/-- **Fibre decomposition.**  The number of pairs of pairs with `δ q.2 = δ q.1` is
the sum over `p ∈ A²` of the fibre `{q ∈ A² : δ q = δ p}`. -/
lemma card_delta_eq_sum_fibers (A : Finset ℤ) (δ : ℤ × ℤ → ℤ) :
    (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
        (fun q : (ℤ × ℤ) × (ℤ × ℤ) => δ q.2 = δ q.1)).card =
      ∑ p ∈ A ×ˢ A, ((A ×ˢ A).filter (fun q : ℤ × ℤ => δ q = δ p)).card := by
  have h1 : (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
      (fun q : (ℤ × ℤ) × (ℤ × ℤ) => δ q.2 = δ q.1)).card
      = ∑ _ ∈ ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
        (fun q : (ℤ × ℤ) × (ℤ × ℤ) => δ q.2 = δ q.1), (1 : ℕ) :=
    Finset.card_eq_sum_ones _
  rw [h1, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]

/-- Fibres of `δ p = p.1³ − p.2³` over nonzero values are bounded by `τ(|D|)`. -/
lemma fiber_le_divisors (A : Finset ℤ) (N : ℕ)
    (hA : ∀ a ∈ A, 1 ≤ a ∧ (a : ℝ) ≤ N) (D : ℤ) (hD : D ≠ 0) :
    ((A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 ^ 3 - p.2 ^ 3 = D)).card ≤
      (Nat.divisors D.natAbs).card := by
  have hsub : A ×ˢ A ⊆ Icc (1 : ℤ) (N : ℤ) ×ˢ Icc (1 : ℤ) (N : ℤ) := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨(hA p.1 h1).1,
        by exact_mod_cast (hA p.1 h1).2⟩,
      Finset.mem_Icc.mpr ⟨(hA p.2 h2).1, by exact_mod_cast (hA p.2 h2).2⟩⟩
  calc ((A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 ^ 3 - p.2 ^ 3 = D)).card
      ≤ ((Icc (1 : ℤ) (N : ℤ) ×ˢ Icc (1 : ℤ) (N : ℤ)).filter
            (fun p : ℤ × ℤ => p.1 ^ 3 - p.2 ^ 3 = D)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ hsub)
    _ ≤ (Nat.divisors D.natAbs).card := cubic_diff_solutions_le_divisors D hD N

/-- **Counting the collision set.**  With `δ(x,y) = x³ − y³`,
`∑_{p ∈ A²} #{q ∈ A² : δ q = δ p} ≤ |A|² + C·N^η·|A|²` provided
`τ(n) ≤ C · n^(η/3)` for all `n ≥ 1`. -/
lemma sum_fibers_le (A : Finset ℤ) (N : ℕ) (η : ℝ) (hη : 0 < η) (Cd : ℝ)
    (hCd : ∀ n : ℕ, 1 ≤ n → ((Nat.divisors n).card : ℝ) ≤ Cd * (n : ℝ) ^ (η / 3))
    (hA : ∀ a ∈ A, 1 ≤ a ∧ (a : ℝ) ≤ N) :
    ((∑ p ∈ A ×ˢ A,
        ((A ×ˢ A).filter (fun q : ℤ × ℤ => q.1 ^ 3 - q.2 ^ 3 = p.1 ^ 3 - p.2 ^ 3)).card) : ℝ)
      ≤ (A.card : ℝ) ^ 2 + Cd * (N : ℝ) ^ η * (A.card : ℝ) ^ 2 := by
  have hCd1 : (1 : ℝ) ≤ Cd := by
    have h := hCd 1 (Nat.le_refl 1)
    simp only [Nat.divisors_one, Finset.card_singleton, Nat.cast_one, one_rpow] at h
    linarith
  let δ : ℤ × ℤ → ℤ := fun p => p.1 ^ 3 - p.2 ^ 3
  let S : Finset (ℤ × ℤ) := A ×ˢ A
  let F0 : Finset (ℤ × ℤ) := S.filter (fun p => δ p = 0)
  have hF0diag : F0 = (A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 = p.2) := by
    show (A ×ˢ A).filter (fun p : ℤ × ℤ => p.1 ^ 3 - p.2 ^ 3 = 0) = _
    refine Finset.filter_congr (fun p hp => ?_)
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    constructor
    · intro h
      rw [sub_eq_zero] at h
      exact cube_inj p.1 p.2 (hA p.1 h1).1 (hA p.2 h2).1 h
    · intro he
      rw [he, sub_self]
  have hF0card : F0.card = A.card := by rw [hF0diag, card_diag]
  have hF0sub : F0 ⊆ S := Finset.filter_subset _ _
  have hsum_split : ∑ p ∈ S, ((S.filter (fun q => δ q = δ p)).card : ℝ) =
      ∑ p ∈ F0, ((S.filter (fun q => δ q = δ p)).card : ℝ) +
        ∑ p ∈ S \ F0, ((S.filter (fun q => δ q = δ p)).card : ℝ) := by
    rw [← Finset.sum_union, Finset.union_sdiff_of_subset hF0sub]
    exact Finset.disjoint_left.mpr fun p hp1 hp2 => (Finset.mem_sdiff.mp hp2).2 hp1
  have hfiber0 : ∀ p ∈ F0, S.filter (fun q => δ q = δ p) = F0 := by
    intro p hp
    obtain ⟨_, hδp⟩ := Finset.mem_filter.mp hp
    refine Finset.filter_congr (fun q _ =>
      Iff.intro (fun h => h.trans hδp) (fun h => h.trans hδp.symm))
  have hfiber_le0 : ∀ p ∈ F0, ((S.filter (fun q => δ q = δ p)).card : ℝ) = (A.card : ℝ) := by
    intro p hp
    rw [hfiber0 p hp, hF0card]
  have h1 : ∑ p ∈ F0, ((S.filter (fun q => δ q = δ p)).card : ℝ) = (A.card : ℝ) ^ 2 := by
    rw [Finset.sum_congr rfl (fun p hp => hfiber_le0 p hp), Finset.sum_const, hF0card]
    rw [nsmul_eq_mul]
    ring
  have hnle : ∀ p ∈ S, ((δ p).natAbs : ℝ) ≤ (N : ℝ) ^ 3 := by
    intro p hp
    obtain ⟨h1p, h2p⟩ := mem_product.mp hp
    have hx1 : (1 : ℤ) ≤ p.1 := (hA p.1 h1p).1
    have hxN : (p.1 : ℤ) ≤ N := by exact_mod_cast (hA p.1 h1p).2
    have hy1 : (1 : ℤ) ≤ p.2 := (hA p.2 h2p).1
    have hyN : (p.2 : ℤ) ≤ N := by exact_mod_cast (hA p.2 h2p).2
    have hx3 : (p.1 : ℤ) ^ 3 ≤ (N : ℤ) ^ 3 := pow_le_pow_left₀ (by linarith) hxN 3
    have hy3 : (p.2 : ℤ) ^ 3 ≤ (N : ℤ) ^ 3 := pow_le_pow_left₀ (by linarith) hyN 3
    have hp1 : (1 : ℤ) ≤ p.1 ^ 3 := by
      simpa using pow_le_pow_left₀ (by linarith : (0 : ℤ) ≤ 1) hx1 3
    have hq1 : (1 : ℤ) ≤ p.2 ^ 3 := by
      simpa using pow_le_pow_left₀ (by linarith : (0 : ℤ) ≤ 1) hy1 3
    have hle' : δ p ≤ (N : ℤ) ^ 3 := by
      show p.1 ^ 3 - p.2 ^ 3 ≤ (N : ℤ) ^ 3
      linarith
    have hge' : -(N : ℤ) ^ 3 ≤ δ p := by
      show -(N : ℤ) ^ 3 ≤ p.1 ^ 3 - p.2 ^ 3
      linarith
    have habs : |δ p| ≤ (N : ℤ) ^ 3 := abs_le.mpr ⟨hge', hle'⟩
    rw [Int.abs_eq_natAbs, ← Nat.cast_pow] at habs
    exact_mod_cast habs
  have hfiber_le1 : ∀ p ∈ S \ F0, ((S.filter (fun q => δ q = δ p)).card : ℝ) ≤
      Cd * (N : ℝ) ^ η := by
    intro p hp
    obtain ⟨hpS, hpF⟩ := Finset.mem_sdiff.mp hp
    have hδp : δ p ≠ 0 := fun he => hpF (Finset.mem_filter.mpr ⟨hpS, he⟩)
    have hcard : ((S.filter (fun q => δ q = δ p)).card : ℝ) ≤
        ((Nat.divisors (δ p).natAbs).card : ℝ) := by
      exact_mod_cast fiber_le_divisors A N hA (δ p) hδp
    have hn1 : 1 ≤ (δ p).natAbs := by
      have hpos : 0 < (δ p).natAbs := Int.natAbs_pos.mpr hδp
      omega
    have htau : ((Nat.divisors (δ p).natAbs).card : ℝ) ≤ Cd * ((δ p).natAbs : ℝ) ^ (η / 3) :=
      hCd _ hn1
    have hdle : ((δ p).natAbs : ℝ) ^ (η / 3) ≤ (N : ℝ) ^ η := by
      refine (Real.rpow_le_rpow (Nat.cast_nonneg _) (hnle p hpS) (by linarith)).trans ?_
      refine le_of_eq ?_
      rw [← rpow_natCast_mul (by positivity : (0 : ℝ) ≤ (N : ℝ)) 3 (η / 3)]
      refine congrArg (fun e : ℝ => (N : ℝ) ^ e) ?_
      push_cast
      ring
    calc ((S.filter (fun q => δ q = δ p)).card : ℝ) ≤ Cd * ((δ p).natAbs : ℝ) ^ (η / 3) :=
        hcard.trans htau
      _ ≤ Cd * (N : ℝ) ^ η :=
        mul_le_mul_of_nonneg_left hdle (by linarith [hCd1])
  have h2 : ∑ p ∈ S \ F0, ((S.filter (fun q => δ q = δ p)).card : ℝ) ≤
      Cd * (N : ℝ) ^ η * (A.card : ℝ) ^ 2 := by
    refine (Finset.sum_le_sum (fun p hp => hfiber_le1 p hp)).trans ?_
    have h3 : ∑ p ∈ S \ F0, Cd * (N : ℝ) ^ η ≤ ∑ p ∈ S, Cd * (N : ℝ) ^ η :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun _ _ _ => mul_nonneg (by linarith [hCd1] : (0 : ℝ) ≤ Cd)
          (Real.rpow_nonneg (Nat.cast_nonneg N) η))
    have h4 : ∑ p ∈ S, Cd * (N : ℝ) ^ η = (S.card : ℝ) * (Cd * (N : ℝ) ^ η) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h5 : (S.card : ℝ) = (A.card : ℝ) * (A.card : ℝ) := by
      show ((A ×ˢ A).card : ℝ) = (A.card : ℝ) * (A.card : ℝ)
      rw [Finset.card_product]
      norm_cast
    calc ∑ p ∈ S \ F0, Cd * (N : ℝ) ^ η ≤ ∑ p ∈ S, Cd * (N : ℝ) ^ η := h3
      _ = (S.card : ℝ) * (Cd * (N : ℝ) ^ η) := h4
      _ = ((A.card : ℝ) * (A.card : ℝ)) * (Cd * (N : ℝ) ^ η) := by rw [h5]
      _ = (A.card : ℝ) ^ 2 * (Cd * (N : ℝ) ^ η) := by ring
      _ = Cd * (N : ℝ) ^ η * (A.card : ℝ) ^ 2 := by ring
  show ∑ p ∈ A ×ˢ A,
      (((A ×ˢ A).filter (fun q : ℤ × ℤ => q.1 ^ 3 - q.2 ^ 3 = p.1 ^ 3 - p.2 ^ 3)).card : ℝ) ≤
        (A.card : ℝ) ^ 2 + Cd * (N : ℝ) ^ η * (A.card : ℝ) ^ 2
  rw [hsum_split, h1]
  refine add_le_add ?_ h2
  exact le_refl _

/-! ## 7. 第八矩（8d-iii）：`rCount`、积分恒等式、`∫‖S‖⁸ ≤ C·N^(5+η)` -/

/-- 平方范数展开（`normSq_sum_E` 推广到任意指标类型）。 -/
lemma normSq_sum_E_gen {ι : Type*} [DecidableEq ι] (s : Finset ι) (g : ι → ℤ) (θ : ℝ) :
    ((‖∑ i ∈ s, E (((g i : ℤ) : ℝ) * θ)‖ ^ 2 : ℝ) : ℂ)
      = ∑ p ∈ s ×ˢ s, E ((((g p.1 - g p.2 : ℤ) : ℝ) * θ)) := by
  have hconj : conj (∑ i ∈ s, E (((g i : ℤ) : ℝ) * θ))
      = ∑ i ∈ s, E ((((-g i : ℤ) : ℝ) * θ)) := by
    rw [map_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [eneg]
    congr 1
    push_cast
    ring
  have sqnorm : ((‖∑ i ∈ s, E (((g i : ℤ) : ℝ) * θ)‖ ^ 2 : ℝ) : ℂ)
      = (∑ i ∈ s, E (((g i : ℤ) : ℝ) * θ)) * conj (∑ i ∈ s, E (((g i : ℤ) : ℝ) * θ)) := by
    rw [Complex.mul_conj', Complex.ofReal_pow]
  rw [sqnorm, hconj, Finset.sum_mul_sum, Finset.sum_product]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  rw [← phase_add]
  congr 1
  push_cast
  ring

/-- 有限和连续（本 Mathlib 无 `continuous_sum`，用归纳）。 -/
lemma continuous_sum_E {ι : Type*} [DecidableEq ι] (s : Finset ι) (c : ι → ℝ) :
    Continuous (fun θ : ℝ => ∑ i ∈ s, E (c i * θ)) := by
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.sum_empty]
    exact continuous_const
  · intro i t hi ht
    simp only [Finset.sum_insert hi]
    refine Continuous.add ?_ ht
    exact continuous_E_mul (c i)

/-- 四元组值函数 `gq q = x³+y³−z³−w³`。 -/
def gq (q : (ℤ × ℤ) × (ℤ × ℤ)) : ℤ := q.1.1 ^ 3 + q.1.2 ^ 3 - q.2.1 ^ 3 - q.2.2 ^ 3

/-- `r(v) = #{(x,y,z,w) ∈ [1,N]⁴ : x³+y³−z³−w³ = v}`。 -/
noncomputable def rCount (N : ℕ) (v : ℤ) : ℕ :=
  (((A N ×ˢ A N) ×ˢ (A N ×ˢ A N)).filter
      (fun q : (ℤ × ℤ) × (ℤ × ℤ) => gq q = v)).card

/-- `[1,N]` 的基数。 -/
lemma card_A (N : ℕ) : (A N).card = N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [A]
  · rw [A]
    have h := Int.card_Icc_of_le (a := (1 : ℤ)) (b := (N : ℤ))
      (by omega : (1 : ℤ) ≤ (N : ℤ) + 1)
    omega

/-- 逐点展开：`‖S θ‖⁴ · E(−vθ) = Σ_q E((gq q − v)θ)`。 -/
lemma fourth_mul_E_point (N : ℕ) (v : ℤ) (θ : ℝ) :
    ((‖goldbachSum (fun n : ℤ => n ^ 3) (A N) θ‖ ^ 4 : ℝ) : ℂ) * E (-((v : ℝ) * θ))
      = ∑ q ∈ (A N ×ˢ A N) ×ˢ (A N ×ˢ A N), E (((gq q - v : ℤ) : ℝ) * θ) := by
  set sg : ℤ × ℤ → ℤ := fun p => p.1 ^ 3 + p.2 ^ 3 with hsg
  have hcast : ((‖goldbachSum (fun n : ℤ => n ^ 3) (A N) θ‖ ^ 4 : ℝ) : ℂ)
      = ((‖∑ p ∈ A N ×ˢ A N, E (((sg p : ℤ) : ℝ) * θ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [fourth_moment_point]
  rw [hcast, normSq_sum_E_gen (s := A N ×ˢ A N) (g := sg) θ, Finset.sum_mul]
  refine sum_congr rfl (fun q _ => ?_)
  show E ((((sg q.1 - sg q.2 : ℤ) : ℝ) * θ)) * E (-((v : ℝ) * θ))
      = E (((gq q - v : ℤ) : ℝ) * θ)
  rw [← phase_add]
  congr 1
  unfold sg gq
  push_cast
  ring

theorem integral_normSq_sq_mul_E (N : ℕ) (v : ℤ) :
    ∫ θ in (0:ℝ)..1, ‖goldbachSum (fun n : ℤ => n^3) (Finset.Icc (1:ℤ) (N:ℤ)) θ‖ ^ 4
      * E (-((v:ℝ) * θ)) = (rCount N v : ℂ) := by
  have hpoint : ∀ θ : ℝ, ‖goldbachSum (fun n : ℤ => n^3) (Finset.Icc (1:ℤ) (N:ℤ)) θ‖ ^ 4
      * E (-((v:ℝ) * θ))
      = ∑ q ∈ (A N ×ˢ A N) ×ˢ (A N ×ˢ A N), E (((gq q - v : ℤ) : ℝ) * θ) := by
    intro θ
    show ((‖goldbachSum (fun n : ℤ => n ^ 3) (Finset.Icc (1 : ℤ) (N : ℤ)) θ‖ : ℂ) ^ 4)
        * E (-((v : ℝ) * θ)) = _
    rw [← Complex.ofReal_pow]
    exact fourth_mul_E_point N v θ
  rw [intervalIntegral.integral_congr (fun θ _ => hpoint θ)]
  rw [intervalIntegral.integral_finsetSum (fun q _ =>
    (continuous_E_mul _).intervalIntegrable 0 1)]
  simp_rw [fourier_mode, sub_eq_zero]
  rw [← Finset.sum_filter]
  simp only [rCount, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- `gq q` 落在 `V N` 内（每项 `|·| ≤ N³`，和 `≤ 2N³ ≤ 12N³`）。 -/
lemma gq_bound (N : ℕ) (q : (ℤ × ℤ) × (ℤ × ℤ))
    (hq : q ∈ (A N ×ˢ A N) ×ˢ (A N ×ˢ A N)) : gq q ∈ V N := by
  obtain ⟨hpq1, hpq2⟩ := Finset.mem_product.mp hq
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hpq1
  obtain ⟨hc, hd⟩ := Finset.mem_product.mp hpq2
  rw [A, Finset.mem_Icc] at ha hb hc hd
  have hN3 : 0 ≤ (N : ℤ) ^ 3 := pow_nonneg (Nat.cast_nonneg N) 3
  have ha3 : q.1.1 ^ 3 ≤ (N : ℤ) ^ 3 := pow_le_pow_left₀ (by omega : (0 : ℤ) ≤ q.1.1) ha.2 3
  have hb3 : q.1.2 ^ 3 ≤ (N : ℤ) ^ 3 := pow_le_pow_left₀ (by omega : (0 : ℤ) ≤ q.1.2) hb.2 3
  have hc3 : q.2.1 ^ 3 ≤ (N : ℤ) ^ 3 := pow_le_pow_left₀ (by omega : (0 : ℤ) ≤ q.2.1) hc.2 3
  have hd3 : q.2.2 ^ 3 ≤ (N : ℤ) ^ 3 := pow_le_pow_left₀ (by omega : (0 : ℤ) ≤ q.2.2) hd.2 3
  have ha0 : 0 ≤ q.1.1 ^ 3 := pow_nonneg (by omega : (0 : ℤ) ≤ q.1.1) 3
  have hb0 : 0 ≤ q.1.2 ^ 3 := pow_nonneg (by omega : (0 : ℤ) ≤ q.1.2) 3
  have hc0 : 0 ≤ q.2.1 ^ 3 := pow_nonneg (by omega : (0 : ℤ) ≤ q.2.1) 3
  have hd0 : 0 ≤ q.2.2 ^ 3 := pow_nonneg (by omega : (0 : ℤ) ≤ q.2.2) 3
  rw [V, gq]
  refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
  · nlinarith [hN3, ha0, hb0, hc3, hd3]
  · nlinarith [hN3, ha3, hb3, hc0, hd0]

theorem rCount_sum_le (N : ℕ) : ∑ v ∈ V N, (rCount N v : ℝ) ≤ (N : ℝ) ^ 4 := by
  set s : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := (A N ×ˢ A N) ×ˢ (A N ×ˢ A N) with hs
  have hmaps : ∀ q ∈ s, gq q ∈ V N := fun q hq => gq_bound N q hq
  have hcard : s.card = (A N).card ^ 4 := by
    rw [hs, Finset.card_product, Finset.card_product]
    ring
  calc ∑ v ∈ V N, (rCount N v : ℝ)
      = ∑ v ∈ V N, ((s.filter (fun q => gq q = v)).card : ℝ) := by
          simp only [rCount, hs]
    _ = ∑ v ∈ V N, ∑ q ∈ s.filter (fun q => gq q = v), (1 : ℝ) := by
          refine sum_congr rfl (fun v _ => ?_)
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ q ∈ s, (1 : ℝ) := Finset.sum_fiberwise_of_maps_to' hmaps fun _ => (1 : ℝ)
    _ = (s.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = ((A N).card ^ 4 : ℝ) := by rw [hcard]; norm_cast
    _ = (N : ℝ) ^ 4 := by rw [card_A]
    _ ≤ (N : ℝ) ^ 4 := le_refl _

/-- `r(0) ≤ C·N^(2+η)`：I4 的碰撞计数（纤维 + 除数界）。 -/
theorem rCount_zero_le (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → (rCount N 0 : ℝ) ≤ C * (N : ℝ) ^ (2 + η) := by
  obtain ⟨Cd, _hCd0, hCd⟩ := exists_card_divisors_le_rpow (η / 3) (by linarith)
  refine ⟨Cd + 2, by linarith, fun N hN => ?_⟩
  have hA : ∀ a ∈ A N, 1 ≤ a ∧ (a : ℝ) ≤ (N : ℝ) := by
    intro a ha
    rw [A, Finset.mem_Icc] at ha
    exact ⟨ha.1, by exact_mod_cast ha.2⟩
  have h1 : (rCount N 0 : ℝ)
      = (((A N ×ˢ A N) ×ˢ (A N ×ˢ A N)).filter
          (fun q : (ℤ × ℤ) × (ℤ × ℤ) =>
            q.1.1 ^ 3 + q.1.2 ^ 3 = q.2.1 ^ 3 + q.2.2 ^ 3)).card := by
    unfold rCount
    refine congrArg (fun F : Finset ((ℤ × ℤ) × (ℤ × ℤ)) => (F.card : ℝ))
      (Finset.filter_congr (fun q _ => ?_))
    simp only [gq]
    omega
  have h2 : (((A N ×ˢ A N) ×ˢ (A N ×ˢ A N)).filter
        (fun q : (ℤ × ℤ) × (ℤ × ℤ) =>
          q.1.1 ^ 3 + q.1.2 ^ 3 = q.2.1 ^ 3 + q.2.2 ^ 3)).card
      = (((A N ×ˢ A N) ×ˢ (A N ×ˢ A N)).filter
          (fun q : (ℤ × ℤ) × (ℤ × ℤ) =>
            q.2.1 ^ 3 - q.2.2 ^ 3 = q.1.1 ^ 3 - q.1.2 ^ 3)).card :=
    card_flip_delta (A N)
  have h3 : (((A N ×ˢ A N) ×ˢ (A N ×ˢ A N)).filter
        (fun q : (ℤ × ℤ) × (ℤ × ℤ) =>
          q.2.1 ^ 3 - q.2.2 ^ 3 = q.1.1 ^ 3 - q.1.2 ^ 3)).card
      = ∑ p ∈ A N ×ˢ A N, ((A N ×ˢ A N).filter
          (fun q : ℤ × ℤ => q.1 ^ 3 - q.2 ^ 3 = p.1 ^ 3 - p.2 ^ 3)).card :=
    card_delta_eq_sum_fibers (A N) (fun p : ℤ × ℤ => p.1 ^ 3 - p.2 ^ 3)
  have h4 : (∑ p ∈ A N ×ˢ A N, ((A N ×ˢ A N).filter
        (fun q : ℤ × ℤ => q.1 ^ 3 - q.2 ^ 3 = p.1 ^ 3 - p.2 ^ 3)).card : ℝ)
      ≤ (A N).card ^ 2 + Cd * (N : ℝ) ^ η * (A N).card ^ 2 :=
    sum_fibers_le (A N) N η hη Cd hCd hA
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have h2e : (2 : ℝ) ≤ 2 + η := by linarith
  have hrpow2 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ (2 + η) := by
    calc (N : ℝ) ^ 2 = (N : ℝ) ^ (2 : ℝ) := (Real.rpow_two _).symm
      _ ≤ (N : ℝ) ^ (2 + η) := Real.rpow_le_rpow_of_exponent_le hN1 h2e
  calc (rCount N 0 : ℝ)
      = (((A N ×ˢ A N) ×ˢ (A N ×ˢ A N)).filter
            (fun q : (ℤ × ℤ) × (ℤ × ℤ) =>
              q.1.1 ^ 3 + q.1.2 ^ 3 = q.2.1 ^ 3 + q.2.2 ^ 3)).card := by rw [h1]
    _ = (((A N ×ˢ A N) ×ˢ (A N ×ˢ A N)).filter
            (fun q : (ℤ × ℤ) × (ℤ × ℤ) =>
              q.2.1 ^ 3 - q.2.2 ^ 3 = q.1.1 ^ 3 - q.1.2 ^ 3)).card := by rw [h2]
    _ = (∑ p ∈ A N ×ˢ A N, ((A N ×ˢ A N).filter
            (fun q : ℤ × ℤ => q.1 ^ 3 - q.2 ^ 3 = p.1 ^ 3 - p.2 ^ 3)).card : ℝ) := by
          rw [h3]
          push_cast
          rfl
    _ ≤ (A N).card ^ 2 + Cd * (N : ℝ) ^ η * (A N).card ^ 2 := h4
    _ = (N : ℝ) ^ 2 + Cd * ((N : ℝ) ^ η * (N : ℝ) ^ 2) := by
          rw [card_A]
          ring
    _ = (N : ℝ) ^ 2 + Cd * (N : ℝ) ^ (2 + η) := by
          rw [← Real.rpow_two, ← Real.rpow_add hN0]
          rw [show ((η : ℝ) + 2) = 2 + η by ring]
    _ ≤ (N : ℝ) ^ (2 + η) + Cd * (N : ℝ) ^ (2 + η) :=
          _root_.add_le_add hrpow2 le_rfl
    _ = (1 + Cd) * (N : ℝ) ^ (2 + η) := by ring
    _ ≤ (Cd + 2) * (N : ℝ) ^ (2 + η) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _)

/-- 逐频积分：`∫₀¹ ‖S θ‖⁴ cos(2πvθ) dθ = r(v)`。 -/
theorem integral_normSq_four_mul_cos (N : ℕ) (v : ℤ) :
    ∫ θ in (0:ℝ)..1, Real.cos (2 * Real.pi * (v:ℝ) * θ)
      * ‖goldbachSum (fun n : ℤ => n^3) (Finset.Icc (1:ℤ) (N:ℤ)) θ‖ ^ 4
      = (rCount N v : ℝ) := by
  set S : ℝ → ℂ := fun θ => goldbachSum (fun n : ℤ => n ^ 3) (Finset.Icc (1 : ℤ) (N : ℤ)) θ
    with hS
  set F : ℝ → ℂ := fun θ => (‖S θ‖ : ℂ) ^ 4 * E (-((v : ℝ) * θ)) with hF
  have hA : ∫ θ in (0:ℝ)..1, F θ = (rCount N v : ℂ) := by
    simpa only [hF, hS] using integral_normSq_sq_mul_E N v
  have hre : (∫ θ in (0:ℝ)..1, F θ).re = (rCount N v : ℝ) := by
    rw [hA, Complex.natCast_re]
  have hcontS : Continuous S := by
    rw [hS]
    unfold goldbachSum
    exact continuous_sum_E _ _
  have hcontF : Continuous F := by
    show Continuous (fun θ => (‖S θ‖ : ℂ) ^ 4 * E (-((v : ℝ) * θ)))
    refine Continuous.mul ?_ ?_
    · exact (Complex.continuous_ofReal.comp hcontS.norm).pow 4
    · exact Continuous.congr (continuous_E_mul (-(v : ℝ))) fun θ => congrArg E (by ring)
  have hI : (∫ θ in (0:ℝ)..1, (F θ).re) = (∫ θ in (0:ℝ)..1, F θ).re := by
    have h01 : (0 : ℝ) ≤ 1 := le_of_lt zero_lt_one
    have hii : MeasureTheory.Integrable F (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      (hcontF.intervalIntegrable 0 1).1
    rw [intervalIntegral.integral_of_le h01, intervalIntegral.integral_of_le h01]
    exact integral_re hii
  have hpoint : ∀ θ : ℝ, (F θ).re = Real.cos (2 * Real.pi * (v:ℝ) * θ) * ‖S θ‖ ^ 4 := by
    intro θ
    show (((‖S θ‖ : ℂ) ^ 4) * E (-((v : ℝ) * θ))).re = _
    rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, E_re]
    rw [show (2 : ℝ) * Real.pi * (-((v : ℝ) * θ)) = -(2 * Real.pi * ((v : ℝ) * θ)) by ring,
      Real.cos_neg,
      show (2 : ℝ) * Real.pi * ((v : ℝ) * θ) = 2 * Real.pi * (v : ℝ) * θ by ring]
    ring
  rw [← hre, ← hI]
  refine intervalIntegral.integral_congr ?_
  intro θ _
  simp only [hpoint, hS]

theorem eighth_moment_le (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∫ θ in (0:ℝ)..1, ‖goldbachSum (fun n : ℤ => n^3) (Finset.Icc (1:ℤ) (N:ℤ)) θ‖ ^ 8
        ≤ C * (N : ℝ) ^ (5 + η) := by
  obtain ⟨Cη, hCη0, hCη⟩ := exists_cCount_le_rpow η hη
  obtain ⟨C4, hC40, hC4⟩ := rCount_zero_le η hη
  refine ⟨3 * (27 * C4 + Cη) + 1, by positivity, fun N hN => ?_⟩
  set S : ℝ → ℂ := fun θ => goldbachSum (fun n : ℤ => n ^ 3) (Finset.Icc (1 : ℤ) (N : ℤ)) θ
    with hS
  set G : ℝ → ℝ := fun θ => ∑ v ∈ V N, (cCount N v : ℝ) * Real.cos (2 * Real.pi * (v : ℝ) * θ)
    with hG
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have h2N1 : (2 : ℝ) * (N : ℝ) + 1 ≤ 3 * (N : ℝ) := by linarith
  have hI8 : ∀ θ, ‖S θ‖ ^ 4 ≤ (2 * (N : ℝ) + 1) * G θ := fun θ => norm_pow_four_le_cos_sum N hN θ
  have hcontS : Continuous S := by
    rw [hS]
    unfold goldbachSum
    exact continuous_sum_E _ _
  have hcont8 : Continuous (fun θ : ℝ => ‖S θ‖ ^ 8) := (hcontS.norm.pow 8)
  have hcontG : Continuous G := by
    unfold G
    fun_prop
  have hcontU : Continuous (fun θ : ℝ => (2 * (N : ℝ) + 1) * G θ * ‖S θ‖ ^ 4) :=
    Continuous.mul (Continuous.mul continuous_const hcontG) (hcontS.norm.pow 4)
  have h8 : ∀ θ, ‖S θ‖ ^ 8 ≤ (2 * (N : ℝ) + 1) * G θ * ‖S θ‖ ^ 4 := by
    intro θ
    have hpow : ‖S θ‖ ^ 8 = ‖S θ‖ ^ 4 * ‖S θ‖ ^ 4 := pow_add _ 4 4
    rw [hpow]
    exact mul_le_mul_of_nonneg_right (hI8 θ) (pow_nonneg (norm_nonneg _) 4)
  have hmono : ∫ θ in (0:ℝ)..1, ‖S θ‖ ^ 8
      ≤ ∫ θ in (0:ℝ)..1, (2 * (N : ℝ) + 1) * G θ * ‖S θ‖ ^ 4 :=
    intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (hcont8.intervalIntegrable 0 1) (hcontU.intervalIntegrable 0 1) (fun x _ => h8 x)
  have htermC : ∀ v : ℤ, Continuous (fun θ : ℝ =>
      (2 * (N : ℝ) + 1) * ((cCount N v : ℝ) * Real.cos (2 * Real.pi * (v : ℝ) * θ)) * ‖S θ‖ ^ 4) := by
    intro v
    refine Continuous.mul ?_ (hcontS.norm.pow 4)
    refine Continuous.mul continuous_const ?_
    refine Continuous.mul continuous_const ?_
    exact Real.continuous_cos.comp (Continuous.mul continuous_const continuous_id)
  have hint : ∫ θ in (0:ℝ)..1, (2 * (N : ℝ) + 1) * G θ * ‖S θ‖ ^ 4
      = ∑ v ∈ V N, ∫ θ in (0:ℝ)..1, (2 * (N : ℝ) + 1)
          * ((cCount N v : ℝ) * Real.cos (2 * Real.pi * (v : ℝ) * θ)) * ‖S θ‖ ^ 4 := by
    have hp : (fun θ : ℝ => (2 * (N : ℝ) + 1) * G θ * ‖S θ‖ ^ 4)
        = (fun θ : ℝ => ∑ v ∈ V N, (2 * (N : ℝ) + 1)
            * ((cCount N v : ℝ) * Real.cos (2 * Real.pi * (v : ℝ) * θ)) * ‖S θ‖ ^ 4) := by
      funext θ
      unfold G
      simp only [mul_sum, Finset.sum_mul]
    rw [hp, intervalIntegral.integral_finsetSum (fun v _ => (htermC v).intervalIntegrable 0 1)]
  have hterm : ∀ v : ℤ, (∫ θ in (0:ℝ)..1,
      (2 * (N : ℝ) + 1) * ((cCount N v : ℝ) * Real.cos (2 * Real.pi * (v : ℝ) * θ)) * ‖S θ‖ ^ 4)
      = (2 * (N : ℝ) + 1) * ((cCount N v : ℝ) * (rCount N v : ℝ)) := by
    intro v
    have h1 : (fun θ : ℝ =>
        (2 * (N : ℝ) + 1) * ((cCount N v : ℝ) * Real.cos (2 * Real.pi * (v : ℝ) * θ)) * ‖S θ‖ ^ 4)
        = (fun θ : ℝ => (2 * (N : ℝ) + 1)
            * ((cCount N v : ℝ) * (Real.cos (2 * Real.pi * (v : ℝ) * θ) * ‖S θ‖ ^ 4))) := by
      funext θ
      ring
    rw [h1, intervalIntegral.integral_const_mul (2 * (N : ℝ) + 1)
      (fun θ : ℝ => (cCount N v : ℝ) * (Real.cos (2 * Real.pi * (v : ℝ) * θ) * ‖S θ‖ ^ 4)),
      intervalIntegral.integral_const_mul (cCount N v : ℝ)
      (fun θ : ℝ => Real.cos (2 * Real.pi * (v : ℝ) * θ) * ‖S θ‖ ^ 4),
      integral_normSq_four_mul_cos]
  have hrhs : ∫ θ in (0:ℝ)..1, (2 * (N : ℝ) + 1) * G θ * ‖S θ‖ ^ 4
      = (2 * (N : ℝ) + 1) * ∑ v ∈ V N, (cCount N v : ℝ) * (rCount N v : ℝ) := by
    rw [hint]
    simp_rw [hterm]
    rw [← Finset.mul_sum]
  have hN3 : (0 : ℤ) ≤ (N : ℤ) ^ 3 := pow_nonneg (Nat.cast_nonneg N) 3
  have h0mem : (0 : ℤ) ∈ V N := by
    show (0 : ℤ) ∈ Finset.Icc (-(12 * (N : ℤ) ^ 3)) (12 * (N : ℤ) ^ 3)
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · nlinarith [hN3]
    · nlinarith [hN3]
  have hsum_le : ∑ v ∈ V N, (cCount N v : ℝ) * (rCount N v : ℝ)
      ≤ (27 * C4 + Cη) * (N : ℝ) ^ (4 + η) := by
    have hsplit : ∑ v ∈ V N, (cCount N v : ℝ) * (rCount N v : ℝ)
        = (cCount N 0 : ℝ) * (rCount N 0 : ℝ)
            + ∑ v ∈ (V N).erase (0 : ℤ), (cCount N v : ℝ) * (rCount N v : ℝ) := by
      rw [add_comm]
      exact (Finset.sum_erase_add (V N)
        (fun v : ℤ => (cCount N v : ℝ) * (rCount N v : ℝ)) h0mem).symm
    rw [hsplit]
    have hA : (cCount N 0 : ℝ) * (rCount N 0 : ℝ) ≤ 27 * C4 * (N : ℝ) ^ (4 + η) := by
      have hc0 : (cCount N 0 : ℝ) ≤ 3 * (2 * (N : ℝ) + 1) ^ 2 := by
        exact_mod_cast cCount_zero_le N
      have hr0 : (rCount N 0 : ℝ) ≤ C4 * (N : ℝ) ^ (2 + η) := hC4 N hN
      have hsq : (3 * (2 * (N : ℝ) + 1) ^ 2 : ℝ) ≤ 27 * (N : ℝ) ^ 2 := by
        have hsq' : (2 * (N : ℝ) + 1) ^ 2 ≤ (3 * (N : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) h2N1 2
        nlinarith [pow_two (3 * (N : ℝ))]
      have hprod : (cCount N 0 : ℝ) * (rCount N 0 : ℝ)
          ≤ 27 * C4 * ((N : ℝ) ^ 2 * (N : ℝ) ^ (2 + η)) := by
        have h1 : (cCount N 0 : ℝ) * (rCount N 0 : ℝ)
            ≤ (3 * (2 * (N : ℝ) + 1) ^ 2) * (C4 * (N : ℝ) ^ (2 + η)) :=
            mul_le_mul hc0 hr0 (by positivity) (by positivity)
        have h2 : (3 * (2 * (N : ℝ) + 1) ^ 2) * (C4 * (N : ℝ) ^ (2 + η))
            ≤ (27 * (N : ℝ) ^ 2) * (C4 * (N : ℝ) ^ (2 + η)) :=
            mul_le_mul_of_nonneg_right hsq (by positivity)
        calc (cCount N 0 : ℝ) * (rCount N 0 : ℝ)
            ≤ (3 * (2 * (N : ℝ) + 1) ^ 2) * (C4 * (N : ℝ) ^ (2 + η)) := h1
          _ ≤ (27 * (N : ℝ) ^ 2) * (C4 * (N : ℝ) ^ (2 + η)) := h2
          _ = 27 * C4 * ((N : ℝ) ^ 2 * (N : ℝ) ^ (2 + η)) := by ring
      calc (cCount N 0 : ℝ) * (rCount N 0 : ℝ)
          ≤ 27 * C4 * ((N : ℝ) ^ 2 * (N : ℝ) ^ (2 + η)) := hprod
        _ = 27 * C4 * (N : ℝ) ^ (4 + η) := by
            rw [← Real.rpow_two, ← Real.rpow_add hN0]
            congr 1
            ring
    have hB : ∑ v ∈ (V N).erase (0 : ℤ), (cCount N v : ℝ) * (rCount N v : ℝ)
        ≤ Cη * (N : ℝ) ^ (4 + η) := by
      have hle1 : ∑ v ∈ (V N).erase (0 : ℤ), (cCount N v : ℝ) * (rCount N v : ℝ)
          ≤ ∑ v ∈ (V N).erase (0 : ℤ), (Cη * (N : ℝ) ^ η) * (rCount N v : ℝ) :=
          Finset.sum_le_sum (fun v hv =>
            mul_le_mul_of_nonneg_right
              (hCη N v (Finset.mem_erase.mp hv).1)
              (Nat.cast_nonneg _))
      have hle2 : ∑ v ∈ (V N).erase (0 : ℤ), (Cη * (N : ℝ) ^ η) * (rCount N v : ℝ)
          = (Cη * (N : ℝ) ^ η) * ∑ v ∈ (V N).erase (0 : ℤ), (rCount N v : ℝ) := by
          rw [Finset.mul_sum]
      have hle3 : ∑ v ∈ (V N).erase (0 : ℤ), (rCount N v : ℝ)
          ≤ ∑ v ∈ V N, (rCount N v : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ => Nat.cast_nonneg _)
      have hle4 : (Cη * (N : ℝ) ^ η) * ∑ v ∈ (V N).erase (0 : ℤ), (rCount N v : ℝ)
          ≤ (Cη * (N : ℝ) ^ η) * (N : ℝ) ^ 4 :=
          (mul_le_mul_of_nonneg_left (hle3.trans (rCount_sum_le N))
            (mul_nonneg (le_of_lt hCη0) (Real.rpow_nonneg (by linarith) _)))
      calc ∑ v ∈ (V N).erase (0 : ℤ), (cCount N v : ℝ) * (rCount N v : ℝ)
          ≤ ∑ v ∈ (V N).erase (0 : ℤ), (Cη * (N : ℝ) ^ η) * (rCount N v : ℝ) := hle1
        _ = (Cη * (N : ℝ) ^ η) * ∑ v ∈ (V N).erase (0 : ℤ), (rCount N v : ℝ) := hle2
        _ ≤ (Cη * (N : ℝ) ^ η) * (N : ℝ) ^ 4 := hle4
        _ = Cη * (N : ℝ) ^ (4 + η) := by
            rw [Real.rpow_add hN0, ← Real.rpow_natCast]
            ring
    have hsum2 : 27 * C4 * (N : ℝ) ^ (4 + η) + Cη * (N : ℝ) ^ (4 + η)
        = (27 * C4 + Cη) * (N : ℝ) ^ (4 + η) := by ring
    rw [← hsum2]
    exact add_le_add hA hB
  calc ∫ θ in (0:ℝ)..1, ‖S θ‖ ^ 8
      ≤ ∫ θ in (0:ℝ)..1, (2 * (N : ℝ) + 1) * G θ * ‖S θ‖ ^ 4 := hmono
    _ = (2 * (N : ℝ) + 1) * ∑ v ∈ V N, (cCount N v : ℝ) * (rCount N v : ℝ) := hrhs
    _ ≤ (3 * (N : ℝ)) * ((27 * C4 + Cη) * (N : ℝ) ^ (4 + η)) :=
          (mul_le_mul_of_nonneg_left hsum_le (by linarith)).trans
            (mul_le_mul_of_nonneg_right h2N1 (by positivity))
    _ = 3 * (27 * C4 + Cη) * (N : ℝ) ^ (5 + η) := by
          have h1 : (N : ℝ) * (N : ℝ) ^ (4 + η) = (N : ℝ) ^ (5 + η) := by
            calc (N : ℝ) * (N : ℝ) ^ (4 + η)
                = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (4 + η) := by rw [Real.rpow_one]
              _ = (N : ℝ) ^ (1 + (4 + η)) := (Real.rpow_add hN0 1 (4 + η)).symm
              _ = (N : ℝ) ^ (5 + η) := by congr 1; ring
          have hrew : (3 * (N : ℝ)) * ((27 * C4 + Cη) * (N : ℝ) ^ (4 + η))
              = 3 * (27 * C4 + Cη) * ((N : ℝ) * (N : ℝ) ^ (4 + η)) := by ring
          rw [hrew, h1]
    _ ≤ (3 * (27 * C4 + Cη) + 1) * (N : ℝ) ^ (5 + η) := by
          have hleC : (3 : ℝ) * (27 * C4 + Cη) ≤ 3 * (27 * C4 + Cη) + 1 := by linarith
          have hp : (0 : ℝ) ≤ (N : ℝ) ^ (5 + η) :=
            Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ (N : ℝ)) _
          exact mul_le_mul_of_nonneg_right hleC hp

/-! ## 7'. Fourth-moment identity + main fourth-moment bound (from `ModuleI4.lean`;
the collision-counting chain `card_divisors_eq_prod` … `sum_fibers_le` is already in §5–6 above) -/

/-- **Parseval/orthogonality identity (`r = 1`) for a general finite index set.**

For an integer-valued coefficient function `g` on a finite set `s`,

  `∫₀¹ ‖∑_{i ∈ s} exp(2πi g(i) t)‖² dt = #{(i,j) ∈ s × s : g(i) = g(j)}`. -/
theorem integral_normSq_eq_card_general {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (g : ι → ℤ) :
    (∫ t in (0 : ℝ)..1, ‖∑ i ∈ s, E ((g i : ℝ) * t)‖ ^ 2) =
      ((s ×ˢ s).filter (fun p : ι × ι => g p.1 = g p.2)).card := by
  classical
  have hconj : ∀ t : ℝ, conj (∑ i ∈ s, E ((g i : ℝ) * t)) =
      ∑ i ∈ s, E ((-((g i : ℝ))) * t) := by
    intro t
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [eneg]
    congr 1
    ring
  have sqnorm : ∀ t : ℝ, ((‖∑ i ∈ s, E ((g i : ℝ) * t)‖ ^ 2 : ℝ) : ℂ) =
      (∑ i ∈ s, E ((g i : ℝ) * t)) * conj (∑ i ∈ s, E ((g i : ℝ) * t)) := by
    intro t
    rw [Complex.mul_conj', Complex.ofReal_pow]
  have point : ∀ t : ℝ, ((‖∑ i ∈ s, E ((g i : ℝ) * t)‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ s ×ˢ s, E ((((g p.1 - g p.2) : ℤ) : ℝ) * t) := by
    intro t
    rw [sqnorm t, hconj t, Finset.sum_mul_sum, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [← phase_add]
    congr 1
    push_cast
    ring
  have ortho : ∀ p : ι × ι,
      (∫ t in (0 : ℝ)..1, E ((((g p.1 - g p.2) : ℤ) : ℝ) * t)) =
        if g p.1 = g p.2 then 1 else 0 := by
    intro p
    simp only [fourier_mode, sub_eq_zero]
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [point]
  rw [intervalIntegral.integral_finsetSum (fun p _ =>
    (continuous_E_mul _).intervalIntegrable ..)]
  simp_rw [ortho]
  rw [← Finset.sum_filter]
  push_cast
  simp

/-- **Fourth-moment identity.** `∫₀¹ ‖S(t)‖⁴ dt` equals the number of pairs of
pairs `((y₁,y₂),(z₁,z₂)) ∈ (A²)²` with `y₁³ + y₂³ = z₁³ + z₂³`. -/
theorem fourth_moment_eq_card (A : Finset ℤ) :
    (∫ t in (0 : ℝ)..1, ‖goldbachSum (fun n : ℤ => n ^ 3) A t‖ ^ 4) =
      ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
          (fun q : (ℤ × ℤ) × (ℤ × ℤ) =>
            q.1.1 ^ 3 + q.1.2 ^ 3 = q.2.1 ^ 3 + q.2.2 ^ 3)).card : ℝ) := by
  refine (intervalIntegral.integral_congr (fun t _ => fourth_moment_point A t)).trans ?_
  rw [integral_normSq_eq_card_general (s := A ×ˢ A)
    (g := fun p : ℤ × ℤ => p.1 ^ 3 + p.2 ^ 3)]

/-- **The fourth moment of the cubic Weyl sum is `≤ C · N^η · |A|²`.** -/
theorem exists_fourth_moment_le (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Finset ℤ) (N : ℕ),
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ (N : ℝ)) →
      ∫ t in (0:ℝ)..1, ‖goldbachSum (fun n : ℤ => n ^ 3) A t‖ ^ 4
        ≤ C * (N : ℝ) ^ η * (A.card : ℝ) ^ 2 := by
  obtain ⟨Cd, _hCd0, hCd⟩ := exists_card_divisors_le_rpow (η / 3) (by linarith)
  refine ⟨1 + Cd, by linarith, fun A N hA => ?_⟩
  have hcardle : (A.card : ℝ) ^ 2 ≤ (N : ℝ) ^ η * (A.card : ℝ) ^ 2 := by
    by_cases hA0 : A = ∅
    · subst hA0
      simp
    · obtain ⟨a, ha⟩ : ∃ a, a ∈ A := Finset.nonempty_iff_ne_empty.mpr hA0
      have h1 : (1 : ℝ) ≤ (N : ℝ) ^ η := by
        have hN : (1 : ℝ) ≤ (N : ℝ) :=
          ((by exact_mod_cast (hA a ha).1 : (1 : ℝ) ≤ (a : ℝ))).trans (hA a ha).2
        exact one_le_rpow hN (le_of_lt hη)
      calc (A.card : ℝ) ^ 2 = 1 * (A.card : ℝ) ^ 2 := by rw [one_mul]
        _ ≤ (N : ℝ) ^ η * (A.card : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
  calc (∫ t in (0 : ℝ)..1, ‖goldbachSum (fun n : ℤ => n ^ 3) A t‖ ^ 4)
      = ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
            (fun q : (ℤ × ℤ) × (ℤ × ℤ) =>
              q.1.1 ^ 3 + q.1.2 ^ 3 = q.2.1 ^ 3 + q.2.2 ^ 3)).card : ℝ) :=
        fourth_moment_eq_card A
    _ = ((((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
            (fun q : (ℤ × ℤ) × (ℤ × ℤ) =>
              q.2.1 ^ 3 - q.2.2 ^ 3 = q.1.1 ^ 3 - q.1.2 ^ 3)).card : ℝ) := by
        congr 1
        exact card_flip_delta A
    _ = (∑ p ∈ A ×ˢ A,
        ((A ×ˢ A).filter (fun q : ℤ × ℤ => q.1 ^ 3 - q.2 ^ 3 = p.1 ^ 3 - p.2 ^ 3)).card : ℝ) := by
        exact_mod_cast card_delta_eq_sum_fibers (A := A)
          (δ := fun p : ℤ × ℤ => p.1 ^ (3 : ℕ) - p.2 ^ (3 : ℕ))
    _ ≤ (A.card : ℝ) ^ 2 + Cd * (N : ℝ) ^ η * (A.card : ℝ) ^ 2 :=
        sum_fibers_le A N η hη Cd hCd hA
    _ ≤ (N : ℝ) ^ η * (A.card : ℝ) ^ 2 + Cd * (N : ℝ) ^ η * (A.card : ℝ) ^ 2 :=
        add_le_add hcardle (le_refl _)
    _ = (1 + Cd) * (N : ℝ) ^ η * (A.card : ℝ) ^ 2 := by ring

/-! ## 8. The sixth moment: Cauchy–Schwarz between the fourth and eighth moments -/

/-- **Cauchy–Schwarz (Hölder `p = q = 2`) for interval integrals of nonnegative
continuous functions.** -/
theorem interval_CauchySchwarz (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) :
    (∫ t in (0:ℝ)..1, f t * g t) ^ 2
      ≤ (∫ t in (0:ℝ)..1, f t ^ 2) * (∫ t in (0:ℝ)..1, g t ^ 2) := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  set μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 1)
  have memLp_two (h : ℝ → ℝ) (hc : Continuous h) (h0 : ∀ x, 0 ≤ h x) :
      MeasureTheory.MemLp h (ENNReal.ofReal 2) μ := by
    obtain ⟨x, _hx, hC⟩ :=
      isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr h01) hc.continuousOn
    refine (MeasureTheory.memLp_top_of_bound hc.aestronglyMeasurable (h x) ?_).mono_exponent
      le_top
    · refine (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
      rw [Real.norm_of_nonneg (h0 t)]
      exact (isMaxOn_iff (s := Set.Icc (0 : ℝ) 1)).mp hC t (Set.Ioc_subset_Icc_self ht)
  have hpq : (2 : ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hI : ∫ t, f t * g t ∂μ ≤
      (∫ t, f t ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) * (∫ t, g t ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
    MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (MeasureTheory.ae_of_all μ hf0) (MeasureTheory.ae_of_all μ hg0)
      (memLp_two f hf hf0) (memLp_two g hg hg0)
  have hfa : (∫ t, f t ^ (2 : ℝ) ∂μ) = ∫ t, f t ^ 2 ∂μ :=
    MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all μ fun t => Real.rpow_two (f t))
  have hgb : (∫ t, g t ^ (2 : ℝ) ∂μ) = ∫ t, g t ^ 2 ∂μ :=
    MeasureTheory.integral_congr_ae (MeasureTheory.ae_of_all μ fun t => Real.rpow_two (g t))
  rw [hfa, hgb] at hI
  have hI0 : 0 ≤ ∫ t, f t * g t ∂μ :=
    MeasureTheory.integral_nonneg_of_ae (MeasureTheory.ae_of_all μ fun t => mul_nonneg (hf0 t) (hg0 t))
  have hA0 : 0 ≤ ∫ t, f t ^ 2 ∂μ :=
    MeasureTheory.integral_nonneg_of_ae (MeasureTheory.ae_of_all μ fun t => pow_nonneg (hf0 t) 2)
  have hB0 : 0 ≤ ∫ t, g t ^ 2 ∂μ :=
    MeasureTheory.integral_nonneg_of_ae (MeasureTheory.ae_of_all μ fun t => pow_nonneg (hg0 t) 2)
  have hX : ((∫ t, f t ^ 2 ∂μ) ^ (1 / (2 : ℝ)) * (∫ t, g t ^ 2 ∂μ) ^ (1 / (2 : ℝ))) ^ 2
      = (∫ t, f t ^ 2 ∂μ) * (∫ t, g t ^ 2 ∂μ) := by
    have eA : (∫ t, f t ^ 2 ∂μ) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ t, f t ^ 2 ∂μ) :=
      (Real.sqrt_eq_rpow _).symm
    have eB : (∫ t, g t ^ 2 ∂μ) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ t, g t ^ 2 ∂μ) :=
      (Real.sqrt_eq_rpow _).symm
    rw [eA, eB, mul_pow, Real.sq_sqrt hA0, Real.sq_sqrt hB0]
  have h1 := mul_self_le_mul_self hI0 hI
  rw [← pow_two, ← pow_two] at h1
  rw [hX] at h1
  rw [intervalIntegral.integral_of_le h01, intervalIntegral.integral_of_le h01,
    intervalIntegral.integral_of_le h01]
  exact h1

/-- **Cauchy–Schwarz between the moments:** `(∫‖S‖⁶)² ≤ (∫‖S‖⁴)·(∫‖S‖⁸)` for the
cubic Hua sum on `[0,1]`. -/
theorem sixth_moment_cauchy_schwarz (N : ℕ) :
    (∫ θ in (0:ℝ)..1, ‖goldbachSum (fun n : ℤ => n ^ 3) (Finset.Icc (1:ℤ) (N:ℤ)) θ‖ ^ 6) ^ 2
      ≤ (∫ θ in (0:ℝ)..1, ‖goldbachSum (fun n : ℤ => n ^ 3) (Finset.Icc (1:ℤ) (N:ℤ)) θ‖ ^ 4)
        * (∫ θ in (0:ℝ)..1, ‖goldbachSum (fun n : ℤ => n ^ 3) (Finset.Icc (1:ℤ) (N:ℤ)) θ‖ ^ 8) := by
  set g : ℝ → ℂ := fun θ => goldbachSum (fun n : ℤ => n ^ 3) (Finset.Icc (1 : ℤ) (N : ℤ)) θ
    with hg
  have hc : Continuous g := by
    rw [hg]
    unfold goldbachSum
    exact continuous_sum_E _ _
  have key := interval_CauchySchwarz (fun θ => ‖g θ‖ ^ 2) (fun θ => ‖g θ‖ ^ 4)
    (hc.norm.pow 2) (hc.norm.pow 4) (fun _ => pow_nonneg (norm_nonneg _) 2)
    (fun _ => pow_nonneg (norm_nonneg _) 4)
  have h6 : (fun θ : ℝ => ‖g θ‖ ^ 2 * ‖g θ‖ ^ 4) = (fun θ : ℝ => ‖g θ‖ ^ 6) := by
    funext θ
    rw [show (6 : ℕ) = 2 + 4 by norm_num, pow_add]
  have h4f : (fun θ : ℝ => (‖g θ‖ ^ 2) ^ 2) = (fun θ : ℝ => ‖g θ‖ ^ 4) := by
    funext θ
    rw [← pow_mul, show (2 * 2 : ℕ) = 4 by norm_num]
  have h8f : (fun θ : ℝ => (‖g θ‖ ^ 4) ^ 2) = (fun θ : ℝ => ‖g θ‖ ^ 8) := by
    funext θ
    rw [← pow_mul, show (4 * 2 : ℕ) = 8 by norm_num]
  rw [h6, h4f, h8f] at key
  exact key

/-- **The sixth moment of the cubic Hua sum is `O_ε(N^{7/2+ε})`.**
Cauchy–Schwarz between `exists_fourth_moment_le (ε/2)` and `eighth_moment_le (ε/2)`. -/
theorem sixth_moment_le (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∫ θ in (0:ℝ)..1, ‖goldbachSum (fun n : ℤ => n ^ 3) (Finset.Icc (1:ℤ) (N:ℤ)) θ‖ ^ 6
        ≤ C * (N : ℝ) ^ ((7 : ℝ) / 2 + ε) := by
  obtain ⟨C4, hC4, h4⟩ := exists_fourth_moment_le (ε / 2) (by linarith)
  obtain ⟨C8, hC8, h8⟩ := eighth_moment_le (ε / 2) (by linarith)
  refine ⟨Real.sqrt (C4 * C8), by positivity, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hmem : ∀ a ∈ Finset.Icc (1:ℤ) (N:ℤ), 1 ≤ a ∧ a ≤ (N : ℝ) := by
    intro a ha
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp ha
    exact ⟨h1, by exact_mod_cast h2⟩
  have hcard : ((Finset.Icc (1:ℤ) (N:ℤ)).card : ℝ) = (N : ℝ) := by
    show ((A N).card : ℝ) = (N : ℝ)
    exact_mod_cast card_A N
  have hI4 : ∫ θ in (0:ℝ)..1, ‖goldbachSum (fun n : ℤ => n ^ 3) (Finset.Icc (1:ℤ) (N:ℤ)) θ‖ ^ 4
      ≤ C4 * (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ 2 := by
    have := h4 (Finset.Icc (1:ℤ) (N:ℤ)) N hmem
    rwa [hcard] at this
  have hI8 : ∫ θ in (0:ℝ)..1, ‖goldbachSum (fun n : ℤ => n ^ 3) (Finset.Icc (1:ℤ) (N:ℤ)) θ‖ ^ 8
      ≤ C8 * (N : ℝ) ^ (5 + ε / 2) := h8 N hN
  have hprod : C4 * (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ 2 * (C8 * (N : ℝ) ^ (5 + ε / 2))
      = C4 * C8 * (N : ℝ) ^ (7 + ε) := by
    have e0 : (N : ℝ) ^ (2 : ℕ) = (N : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast _ _).symm
    have e1 : C4 * (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ (2 : ℝ) = C4 * (N : ℝ) ^ (2 + ε / 2) := by
      rw [mul_assoc, ← Real.rpow_add hN0, show (ε / 2 + (2 : ℝ) : ℝ) = 2 + ε / 2 by ring]
    have e2 : (N : ℝ) ^ (2 + ε / 2) * (N : ℝ) ^ (5 + ε / 2)
        = (N : ℝ) ^ (7 + ε) := by
      rw [← Real.rpow_add hN0, show ((2 + ε / 2) + (5 + ε / 2) : ℝ) = 7 + ε by ring]
    rw [e0, e1, (show C4 * (N : ℝ) ^ (2 + ε / 2) * (C8 * (N : ℝ) ^ (5 + ε / 2))
        = C4 * C8 * ((N : ℝ) ^ (2 + ε / 2) * (N : ℝ) ^ (5 + ε / 2)) by ring), e2]
  have h80 : 0 ≤ ∫ θ in (0:ℝ)..1,
      ‖goldbachSum (fun n : ℤ => n ^ 3) (Finset.Icc (1:ℤ) (N:ℤ)) θ‖ ^ 8 :=
    intervalIntegral.integral_nonneg zero_le_one fun θ _ => pow_nonneg (norm_nonneg _) 8
  have hY0 : 0 ≤ C4 * (N : ℝ) ^ (ε / 2) * (N : ℝ) ^ 2 := by positivity
  have hsq : (∫ θ in (0:ℝ)..1,
      ‖goldbachSum (fun n : ℤ => n ^ 3) (Finset.Icc (1:ℤ) (N:ℤ)) θ‖ ^ 6) ^ 2
      ≤ C4 * C8 * (N : ℝ) ^ (7 + ε) := by
    have := (sixth_moment_cauchy_schwarz N).trans (mul_le_mul hI4 hI8 h80 hY0)
    rwa [hprod] at this
  have h60 : 0 ≤ ∫ θ in (0:ℝ)..1,
      ‖goldbachSum (fun n : ℤ => n ^ 3) (Finset.Icc (1:ℤ) (N:ℤ)) θ‖ ^ 6 :=
    intervalIntegral.integral_nonneg zero_le_one fun θ _ => pow_nonneg (norm_nonneg _) 6
  have hsqrtY : Real.sqrt (C4 * C8 * (N : ℝ) ^ (7 + ε))
      = Real.sqrt (C4 * C8) * (N : ℝ) ^ ((7 + ε) / 2) := by
    have h2 : Real.sqrt ((N : ℝ) ^ (7 + ε)) = (N : ℝ) ^ ((7 + ε) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hN0),
        show ((7 + ε) * (1 / 2) : ℝ) = (7 + ε) / 2 by ring]
    rw [Real.sqrt_mul (by positivity), h2]
  have hle : ∫ θ in (0:ℝ)..1,
      ‖goldbachSum (fun n : ℤ => n ^ 3) (Finset.Icc (1:ℤ) (N:ℤ)) θ‖ ^ 6
      ≤ Real.sqrt (C4 * C8) * (N : ℝ) ^ ((7 + ε) / 2) := by
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq h60, hsqrtY] at this
  calc ∫ θ in (0:ℝ)..1, ‖goldbachSum (fun n : ℤ => n ^ 3) (Finset.Icc (1:ℤ) (N:ℤ)) θ‖ ^ 6
      ≤ Real.sqrt (C4 * C8) * (N : ℝ) ^ ((7 + ε) / 2) := hle
    _ ≤ Real.sqrt (C4 * C8) * (N : ℝ) ^ ((7 : ℝ) / 2 + ε) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) (Real.sqrt_nonneg _)

end HuaI9
