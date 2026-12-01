/-
  ModuleI8a.lean

  四次矩不等式：‖S‖⁴ ≤ (2N+1) · Σ_v c_v cos(2πvθ)。

  路线（与任务说明一致）：
  1. ‖S‖² = Σ_h T_h，其中 h = y − x，(x+h)³ − x³ = h(3x² + 3xh + h²)；
  2. Cauchy–Schwarz：‖Σ_h T_h‖² ≤ #H · Σ_h ‖T_h‖²，#H = 2N+1；
  3. ‖T_h‖² = Σ_l Σ_x E(θ · 3hl(2x+h+l))，三重和按 v = 3hl(2x+h+l) 归并；
  4. |v| ≤ 3·N·N·4N = 12N³；复数和取实部化为余弦和。

  纯 Mathlib。
-/
import Mathlib

open scoped BigOperators ComplexConjugate Interval
open Finset Nat Real

namespace HuaI8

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

end HuaI8
