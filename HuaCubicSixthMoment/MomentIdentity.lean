/-
# The `2m`-th moment of a Weyl sum equals the number of coinciding `m`-tuples

For `S(t) = ∑_{a ∈ A} E(f(a) t)` with `E(x) = exp(2πix)` and any `m ≥ 1`,

  `∫₀¹ ‖S(t)‖^(2m) dt = #{(u, v) ∈ (Fin m → A)² : ∑ᵢ f(u i) = ∑ᵢ f(v i)}`.

Route: `‖S‖^(2m) = ‖S^m‖²` pointwise; `S(t)^m = ∑_{u : Fin m → A} E((∑ᵢ f(u i)) t)`
by expanding the product of sums (`Fintype.prod_sum`); then the `r = 1` Parseval
identity `integral_normSq_eq_card_general` (proved here, following `ModuleM2b.lean`)
applied to the index set `Fin m → A` and coefficient `u ↦ ∑ᵢ f(u i)`.
-/
import Mathlib

open scoped BigOperators ComplexConjugate Interval
open Finset MeasureTheory

namespace HuaMoment2m

set_option maxHeartbeats 2000000

/-! ## Part 1: the additive character -/

/-- Additive character `E t = exp(2πi t)`, declared irreducible so the elaborator
never unfolds it into `Complex.exp`'s tsum during defeq checks. -/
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

lemma E_zero : E 0 = 1 := by
  rw [E_def]
  simp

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
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hkC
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

/-! ## Part 2: the Weyl sum -/

/-- The Weyl sum `S(t) = ∑_{a ∈ A} E(f(a) t)`. -/
noncomputable def goldbachSum (f : ℤ → ℤ) (A : Finset ℤ) (t : ℝ) : ℂ :=
  ∑ a ∈ A, E ((f a : ℝ) * t)

/-! ## Part 3: Parseval identity for a general finite index set -/

/-- **Parseval/orthogonality identity (`r = 1`) for a general finite index set.**

For an integer-valued coefficient function `g` on a finite set `s`,

  `∫₀¹ ‖∑_{i ∈ s} exp(2πi g(i) t)‖² dt = #{(i,j) ∈ s × s : g(i) = g(j)}`.

Same statement and proof shape as `ModuleM2b.lean`, with the irreducible `E`. -/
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

/-! ## Part 4: expanding the `m`-th power of the Weyl sum -/

/-- `E` turns finite sums into finite products. -/
lemma prod_E {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℝ) :
    ∏ i ∈ s, E (x i) = E (∑ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, sum_empty, E_zero]
  | insert a s has ih =>
      rw [prod_insert has, sum_insert has, phase_add, ih]

/-- **`S(t)^m` as a single sum over `m`-tuples.** -/
theorem pow_goldbachSum_eq_sum (m : ℕ) (f : ℤ → ℤ) (A : Finset ℤ) (t : ℝ) :
    goldbachSum f A t ^ m =
      ∑ u : Fin m → ↥A, E ((((∑ i : Fin m, f (u i : ℤ) : ℤ) : ℝ) * t)) := by
  have h1 : goldbachSum f A t ^ m = ∏ i : Fin m, goldbachSum f A t := by
    simp [Finset.prod_const, Fintype.card_fin]
  have h2 : ∏ i : Fin m, goldbachSum f A t =
      ∏ i : Fin m, ∑ a : ↥A, E ((f a : ℝ) * t) :=
    Finset.prod_congr rfl (fun _ _ => by rw [goldbachSum, ← Finset.sum_coe_sort])
  rw [h1, h2, Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [prod_E, ← Finset.sum_mul]
  congr 1
  simp

/-! ## Part 5: the main theorem -/

/-- **The `2m`-th moment of the Weyl sum is the number of coinciding `m`-tuples.**

`∫₀¹ ‖S(t)‖^(2m) dt = #{(u, v) : (Fin m → A) × (Fin m → A) : ∑ᵢ f(u i) = ∑ᵢ f(v i)}`. -/
theorem integral_norm_pow_two_mul_eq_card {m : ℕ} (hm : 1 ≤ m) (f : ℤ → ℤ) (A : Finset ℤ) :
    (∫ t in (0 : ℝ)..1, ‖goldbachSum f A t‖ ^ (2 * m)) =
      ((Finset.univ.filter (fun p : (Fin m → A) × (Fin m → A) =>
        (∑ i, f (p.1 i : ℤ)) = (∑ i, f (p.2 i : ℤ)))).card : ℝ) := by
  classical
  have hpt : ∀ t : ℝ, ‖goldbachSum f A t‖ ^ (2 * m) = ‖goldbachSum f A t ^ m‖ ^ 2 := by
    intro t
    rw [← Nat.mul_comm, pow_mul, norm_pow]
  have hpar := integral_normSq_eq_card_general
    (s := (Finset.univ : Finset (Fin m → ↥A)))
    (g := fun u : Fin m → ↥A => ∑ i : Fin m, f (u i : ℤ))
  have hcongr : (∫ t in (0 : ℝ)..1, ‖goldbachSum f A t‖ ^ (2 * m))
      = ∫ t in (0 : ℝ)..1,
          ‖∑ u : Fin m → ↥A, E ((((∑ i : Fin m, f (u i : ℤ) : ℤ) : ℝ) * t))‖ ^ 2 := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [hpt, pow_goldbachSum_eq_sum m f A t]
  rw [hcongr, hpar]
  rw [Finset.univ_product_univ]

end HuaMoment2m

