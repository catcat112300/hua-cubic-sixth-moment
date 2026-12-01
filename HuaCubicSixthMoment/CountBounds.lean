/-
  ModuleI8b.lean

  两条 `cCount` 纤维估计（namespace `HuaI8b`，定义照抄 `ModuleI8a.lean` §0–§1）：

  1. `cCount_zero_le  : cCount N 0 ≤ 3 * (2*N+1)^2`
     —— `vVal t = 0` ⇒ `h = 0 ∨ l =0 ∨ 2x+h+l = 0`，三种情形各 ≤ `(2N+1)²`。
  2. `exists_cCount_le_rpow : ∃ C > 0, ∀ N v, v ≠ 0 → (cCount N v : ℝ) ≤ C * N^η`
     —— `v ≠ 0` 时 `(x,h,l) ↦ (h,l)` 在纤维上单射；`(h,l)` 由 `(±|h|,±|l|)` 定，
     `|h|,|l| ∈ divisors |m|`（`v = 3m`），故 ≤ `4·τ(|m|)²`；
     用 `exists_card_divisors_le_rpow`（照抄 `ModuleI4.lean`）于 `η/6`：
     `4τ(|m|)² ≤ 4C₀²|m|^{η/3} ≤ 4C₀²(12N³)^{η/3} = 4C₀²·12^{η/3}·N^η`。

  纯 Mathlib。
-/
import Mathlib

open scoped BigOperators ComplexConjugate Interval
open Finset Nat Real

namespace HuaI8b

/-! ## 0. 加性特征（照抄 ModuleI8a.lean） -/

/-- 加性特征 `t ↦ e^{2πit}`。 -/
noncomputable irreducible_def E (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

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

/-! ## 1. 指标集（照抄 ModuleI8a.lean） -/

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

end HuaI8b
