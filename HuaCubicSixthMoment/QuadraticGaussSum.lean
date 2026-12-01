/-
Copyright (c) 2026 The Hua formalization authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

set_option maxHeartbeats 4000000

/-!
# 合模数完全二次 Gauss 和（奇模数）

`q` 奇、`gcd a q = 1` 时 `‖Σ_{x<q} E(a x²/q)‖² = q`。

路线：
1. `‖S‖² = Σ_{u,v<q} E(a(u²−v²)/q)`（双和展开）；
2. 转移到 `ZMod q`，用 `a(u²−v²) = a(u−v)(u+v)`；
3. 双射 `(u,v) ↦ (u−v, u+v)`（`Odd q ⇒ 2 ∈ ZMod qˣ`）；
4. 几何和：`Σ_{t<q} z^t = if z=1 then q else 0`（`z^q = 1`）；
5. `z = 1 ↔ q ∣ a·s ↔ s = 0`，只剩 `s = 0` 一项 `= q`。
-/

open BigOperators Finset Complex

namespace HuaModules

/-- 加性特征 `E(t) = exp(2πi t)`。 -/
noncomputable def E (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

/-- 乘性：`E(x+y) = E x * E y`。 -/
theorem e_add (x y : ℝ) : E (x + y) = E x * E y := by
  unfold E
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- 共轭：`conj (E x) = E (−x)`。 -/
theorem e_neg (x : ℝ) : E (-x) = (starRingEnd ℂ) (E x) := by
  unfold E
  rw [← Complex.exp_conj]
  congr 1
  push_cast
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

/-- `‖E x‖ = 1`。 -/
theorem norm_e (x : ℝ) : ‖E x‖ = 1 := by
  unfold E
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- 整数值：`E(n) = 1`。 -/
theorem e_int (n : ℤ) : E (n : ℝ) = 1 := by
  unfold E
  rw [show (2 * (Real.pi : ℂ) * Complex.I * ((n : ℝ) : ℂ))
        = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]

/-- 整数平移不变：`E(x + n) = E x`。 -/
theorem e_add_int (x : ℝ) (n : ℤ) : E (x + (n : ℝ)) = E x := by
  rw [e_add, e_int, mul_one]

/-- `E x = 1 ↔ x` 是整数。 -/
theorem e_eq_one_iff_int {x : ℝ} : E x = 1 ↔ ∃ n : ℤ, (x : ℂ) = n := by
  unfold E
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h2pi : (2 : ℂ) * (Real.pi : ℂ) * Complex.I ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero
    rw [show (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))
          = (x : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring] at hn
    exact ⟨n, mul_right_cancel₀ h2pi hn⟩
  · rintro ⟨n, hn⟩
    have hx : x = (n : ℝ) := by exact_mod_cast hn
    subst hx
    exact e_int n

/-- 桥梁：`E(X/q)` 只依赖 `X mod q`。 -/
theorem e_div_congr (q : ℕ) (hq : 0 < q) (X Y : ℤ) (h : (X : ZMod q) = (Y : ZMod q)) :
    E ((X : ℝ) / (q : ℝ)) = E ((Y : ℝ) / (q : ℝ)) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨n, hn⟩ := h
  have harg : (Y : ℝ) / (q : ℝ) = (X : ℝ) / (q : ℝ) + (n : ℝ) := by
    field_simp [hq.ne']
    norm_cast
    linarith
  rw [harg, e_add_int]

/-- `E(n·x) = E(x)^n`。 -/
theorem e_nat_mul (x : ℝ) (n : ℕ) : E ((n : ℝ) * x) = E x ^ n := by
  unfold E
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- 几何和：`z^q = 1` 时 `Σ_{i<q} z^i = if z = 1 then q else 0`。 -/
theorem geom_sum_eq_if (z : ℂ) (q : ℕ) (hz : z ^ q = 1) :
    ∑ i ∈ Finset.range q, z ^ i = if z = 1 then (q : ℂ) else 0 := by
  by_cases hz1 : z = 1
  · subst hz1
    simp
  · rw [if_neg hz1]
    have h := geom_sum_mul z q
    rw [hz, sub_self] at h
    rcases eq_zero_or_eq_zero_of_mul_eq_zero h with hsum | hz1'
    · exact hsum
    · exact absurd (sub_eq_zero.mp hz1') hz1

/-- `ZMod q ≃ Fin q`（经 `ZMod.val`）。 -/
noncomputable def zmodFinEquiv (q : ℕ) [NeZero q] : ZMod q ≃ Fin q where
  toFun s := ⟨s.val, ZMod.val_lt s⟩
  invFun i := (i : ZMod q)
  left_inv s := by
    show ((s.val : ℕ) : ZMod q) = s
    simp
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)

/-- `Σ_{x<q} f x = Σ_{s : ZMod q} f s.val`。 -/
lemma sum_range_eq_sum_ZMod (q : ℕ) [NeZero q] (f : ℕ → ℂ) :
    (∑ x ∈ Finset.range q, f x) = ∑ s : ZMod q, f s.val := by
  rw [← Fin.sum_univ_eq_sum_range f]
  exact (Fintype.sum_equiv (zmodFinEquiv q) (fun s : ZMod q => f s.val)
    (fun i : Fin q => f i) (fun s => rfl)).symm

/-- 双变量转移。 -/
lemma sum_range_prod_eq_sum_ZMod2 (q : ℕ) [NeZero q] (f : ℕ → ℕ → ℂ) :
    (∑ u ∈ Finset.range q, ∑ v ∈ Finset.range q, f u v)
      = ∑ s : ZMod q, ∑ t : ZMod q, f s.val t.val := by
  simp_rw [sum_range_eq_sum_ZMod]

/-- 双射 `(u,v) ↦ (u−v, u+v)`（`q` 奇）。 -/
noncomputable def phiEquiv (q : ℕ) (hodd : Odd q) :
    ZMod q × ZMod q ≃ ZMod q × ZMod q :=
  have h2 : IsUnit (2 : ZMod q) := by
    obtain ⟨m, rfl⟩ := hodd
    exact (ZMod.isUnit_iff_coprime 2 _).2
      (by rw [show 2 * m + 1 = 1 + m * 2 by ring, Nat.coprime_add_mul_right_right]
          decide)
  have hw : (2 : ZMod q) * ↑h2.unit⁻¹ = 1 := by
    have key : ∀ w : (ZMod q)ˣ, (↑w : ZMod q) = 2 → (2 : ZMod q) * ↑w⁻¹ = 1 := by
      intro w hw'
      rw [← hw']
      simp only [Units.val_mul, Units.mul_inv, Units.val_one]
    exact key h2.unit h2.unit_spec
  ⟨fun p => (p.1 - p.2, p.1 + p.2),
   fun s => ((s.1 + s.2) * ↑h2.unit⁻¹, (s.2 - s.1) * ↑h2.unit⁻¹),
   fun p => by
     refine Prod.ext ?_ ?_
     · show ((p.1 - p.2) + (p.1 + p.2)) * ↑h2.unit⁻¹ = p.1
       have e1 : ((p.1 - p.2) + (p.1 + p.2)) * ↑h2.unit⁻¹ =
         p.1 * ((2 : ZMod q) * ↑h2.unit⁻¹) := by ring
       rw [e1, hw, mul_one]
     · show ((p.1 + p.2) - (p.1 - p.2)) * ↑h2.unit⁻¹ = p.2
       have e1 : ((p.1 + p.2) - (p.1 - p.2)) * ↑h2.unit⁻¹ =
         p.2 * ((2 : ZMod q) * ↑h2.unit⁻¹) := by ring
       rw [e1, hw, mul_one],
   fun s => by
     refine Prod.ext ?_ ?_
     · show (s.1 + s.2) * ↑h2.unit⁻¹ - (s.2 - s.1) * ↑h2.unit⁻¹ = s.1
       have e1 : (s.1 + s.2) * ↑h2.unit⁻¹ - (s.2 - s.1) * ↑h2.unit⁻¹ =
         s.1 * ((2 : ZMod q) * ↑h2.unit⁻¹) := by ring
       rw [e1, hw, mul_one]
     · show (s.1 + s.2) * ↑h2.unit⁻¹ + (s.2 - s.1) * ↑h2.unit⁻¹ = s.2
       have e1 : (s.1 + s.2) * ↑h2.unit⁻¹ + (s.2 - s.1) * ↑h2.unit⁻¹ =
         s.2 * ((2 : ZMod q) * ↑h2.unit⁻¹) := by ring
       rw [e1, hw, mul_one]⟩

-- 未完成：主定理组装在 h3/h5 两处 heartbeats 超时（详见 agents/quadgauss.md），整条暂时注释。
/-
/-- **合模数完全二次 Gauss 和**：`q` 奇、`gcd a q = 1` 时
`‖Σ_{x<q} E(a x²/q)‖² = q`。 -/
theorem normSq_sum_quadratic_gauss (q : ℕ) (hq : 0 < q) (hodd : Odd q) (a : ℤ)
    (hcop : Int.gcd a q = 1) :
    ‖∑ x ∈ Finset.range q, E ((a : ℝ) * (x : ℝ) ^ 2 / (q : ℝ))‖ ^ 2 = (q : ℝ) := by
  haveI : NeZero q := ⟨hq.ne'⟩
  set S : ℂ := ∑ x ∈ Finset.range q, E ((a : ℝ) * (x : ℝ) ^ 2 / (q : ℝ)) with hS
  -- 第 1 步：双和展开 ‖S‖² = Σ_{u,v} E(a(u²−v²)/q)
  have h1 : ((‖S‖ ^ 2 : ℝ) : ℂ) =
      ∑ u ∈ Finset.range q, ∑ v ∈ Finset.range q,
        E ((a : ℝ) * ((u : ℝ) ^ 2 - (v : ℝ) ^ 2) / (q : ℝ)) := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, hS, map_sum, Finset.sum_mul_sum]
    simp only [← e_neg, ← e_add]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
    congr 1
    field_simp [hq.ne']
    ring
  -- 第 2 步：转移到 ZMod q
  have h2 : (∑ u ∈ Finset.range q, ∑ v ∈ Finset.range q,
      E ((a : ℝ) * ((u : ℝ) ^ 2 - (v : ℝ) ^ 2) / (q : ℝ)))
      = ∑ s : ZMod q, ∑ t : ZMod q,
          E ((a : ℝ) * (((s.val : ℕ) : ℝ) ^ 2 - ((t.val : ℕ) : ℝ) ^ 2) / (q : ℝ)) := by
    rw [sum_range_prod_eq_sum_ZMod2]
  -- 第 3 步：因式分解 a(s²−t²) = a(s−t)(s+t)
  have h3 : (∑ s : ZMod q, ∑ t : ZMod q,
      E ((a : ℝ) * (((s.val : ℕ) : ℝ) ^ 2 - ((t.val : ℕ) : ℝ) ^ 2) / (q : ℝ)))
      = ∑ s : ZMod q, ∑ t : ZMod q,
          E ((a * ((s - t).val : ℤ) * ((s + t).val : ℤ) : ℝ) / (q : ℝ)) := by
    refine Finset.sum_congr rfl (fun s _ => Finset.sum_congr rfl (fun t _ => ?_))
    calc E ((a : ℝ) * (((s.val : ℕ) : ℝ) ^ 2 - ((t.val : ℕ) : ℝ) ^ 2) / (q : ℝ))
        = E ((a * ((s.val : ℤ) ^ 2 - (t.val : ℤ) ^ 2) : ℝ) / (q : ℝ)) := by
            congr 1
      _ = E ((a * ((s - t).val : ℤ) * ((s + t).val : ℤ) : ℝ) / (q : ℝ)) := by
          refine e_div_congr q hq (a * ((s.val : ℤ) ^ 2 - (t.val : ℤ) ^ 2))
            (a * ((s - t).val : ℤ) * ((s + t).val : ℤ)) ?_
          push_cast
          simp only [ZMod.natCast_val, ZMod.cast_id]
          ring
  -- 第 4 步：双射 (s,t) ↦ (s−t, s+t)
  have h4 : (∑ s : ZMod q, ∑ t : ZMod q,
      E ((a * ((s - t).val : ℤ) * ((s + t).val : ℤ) : ℝ) / (q : ℝ)))
      = ∑ p : ZMod q, ∑ r : ZMod q, E ((a * (p.val : ℤ) * (r.val : ℤ) : ℝ) / (q : ℝ)) := by
    simp only [← Finset.sum_product', Finset.univ_product_univ]
    rw [← Equiv.sum_comp (phiEquiv q hodd)
      (fun pp : ZMod q × ZMod q =>
        E ((a * (pp.1.val : ℤ) * (pp.2.val : ℤ) : ℝ) / (q : ℝ)))]
  -- 第 5 步：内层几何和
  have h5 : (∑ p : ZMod q, ∑ r : ZMod q, E ((a * (p.val : ℤ) * (r.val : ℤ) : ℝ) / (q : ℝ)))
      = ∑ p : ZMod q, (if E ((a * (p.val : ℤ) : ℝ) / (q : ℝ)) = 1 then (q : ℂ) else 0) := by
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [← sum_range_eq_sum_ZMod (q := q) (f := fun i : ℕ =>
        E ((a * (p.val : ℤ) * (i : ℤ) : ℝ) / (q : ℝ)))]
    refine (Finset.sum_congr rfl (fun i _ => ?_)).trans
      (geom_sum_eq_if (E ((a * (p.val : ℤ) : ℝ) / (q : ℝ))) q ?_)
    · have harg : ((a * (p.val : ℤ) * (i : ℤ) : ℝ) / (q : ℝ))
          = (i : ℝ) * ((a * (p.val : ℤ) : ℝ) / (q : ℝ)) := by
        push_cast
        field_simp [hq.ne']
        ring
      rw [harg, e_nat_mul i ((a * (p.val : ℤ) : ℝ) / (q : ℝ))]
    · have hzq : E ((a * (p.val : ℤ) : ℝ) / (q : ℝ)) ^ q = 1 := by
        have h1 : E ((a * (p.val : ℤ) : ℝ) / (q : ℝ)) ^ q
            = E ((q : ℝ) * ((a * (p.val : ℤ) : ℝ) / (q : ℝ))) :=
              (e_nat_mul q ((a * (p.val : ℤ) : ℝ) / (q : ℝ))).symm
        rw [h1]
        have harg : (q : ℝ) * ((a * (p.val : ℤ) : ℝ) / (q : ℝ)) = (a * (p.val : ℤ) : ℝ) := by
          field_simp [hq.ne']
        rw [harg, e_int]
      exact hzq
  -- 第 6 步：`E(a·s/q) = 1 ↔ s = 0`
  have hchar : ∀ p : ZMod q, (E ((a * (p.val : ℤ) : ℝ) / (q : ℝ)) = 1) ↔ p = 0 := by
    intro p
    constructor
    · intro h
      obtain ⟨n, hn⟩ := e_eq_one_iff_int.mp h
      -- hn : ((a * p.val : ℝ) / q : ℂ) = (n : ℂ)
      have hx : (a * (p.val : ℤ) : ℝ) / (q : ℝ) = (n : ℝ) := by exact_mod_cast hn
      have hx' : a * (p.val : ℤ) = (q : ℤ) * n := by
        field_simp [hq.ne'] at hx
        exact_mod_cast hx
      have hcop' : IsCoprime (q : ℤ) a :=
        (Int.isCoprime_iff_gcd_eq_one (m := (q : ℤ)) (n := a)).mpr
          (by rw [Int.gcd_comm]; exact hcop)
      have hdvd : (q : ℤ) ∣ (p.val : ℤ) :=
        hcop'.dvd_of_dvd_mul_left ⟨n, hx'⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd
      simpa using hdvd
    · intro h
      subst h
      have h0 : ((a * ((0 : ZMod q).val : ℤ) : ℝ) / (q : ℝ)) = (0 : ℝ) := by
        simp [hq.ne']
      rw [h0]
      simp [E]
  have h6 : (∑ p : ZMod q, (if E ((a * (p.val : ℤ) : ℝ) / (q : ℝ)) = 1 then (q : ℂ) else 0))
      = ∑ p : ZMod q, (if p = 0 then (q : ℂ) else 0) := by
    refine Finset.sum_congr rfl (fun p _ => ?_)
    simp only [hchar p]
  -- 第 7 步：只剩 p = 0 一项
  have h7 : (∑ p : ZMod q, (if p = 0 then (q : ℂ) else 0)) = (q : ℂ) := by
    classical
    exact Fintype.sum_ite_eq' (0 : ZMod q) (fun _ => (q : ℂ))
  have hchain : ((‖S‖ ^ 2 : ℝ) : ℂ) = (q : ℂ) := by rw [h1, h2, h3, h4, h5, h6, h7]
  exact_mod_cast hchain
-/

end HuaModules
