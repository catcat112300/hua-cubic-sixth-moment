/-
  ModuleWeyl2.lean

  Companion to `ModuleWeyl.lean` (which is imported by text, not by `import`,
  since the scratch directory is not a Lake package).  Adds:

  * multiplicativity of the character `E t = exp(2 pi i t)` under powers;
  * the **geometric-series bound** `‖∑_{n<N} e(tn)‖ ≤ 2 / ‖e(t) - 1‖`;
  * the triangle-inequality consequence of the shift reindexing;
  * the cubic specialization of that consequence;
  * a Lipschitz bound `‖e(t) - 1‖ ≤ 2 pi |t|`.

  Everything here is pure Mathlib. No axioms, no sorry.
-/
import Mathlib

open Finset
open scoped Pointwise

namespace HuaWeyl

/-! ## 1. Cubic difference identities over `ℤ` -/

theorem cubic_diff (n m : ℤ) : n ^ 3 - m ^ 3 = (n - m) * (n ^ 2 + n * m + m ^ 2) := by
  ring

theorem cubic_shift (n h : ℤ) : (n + h) ^ 3 - n ^ 3 = h * (3 * n ^ 2 + 3 * n * h + h ^ 2) := by
  rw [cubic_diff (n + h) n]
  have hsub : n + h - n = h := by ring
  rw [hsub]
  ring

/-! ## 2. The exponential phase and the Weyl sum -/

/-- The additive character `t ↦ e^{2πit}`. -/
noncomputable def E (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

/-- The Weyl sum `∑_{n ∈ A} e(t P(n))`. -/
noncomputable def S (P : ℤ → ℤ) (A : Finset ℤ) (t : ℝ) : ℂ := ∑ n ∈ A, E (t * (P n))

/-- Conjugation reverses the sign of the phase. -/
theorem conj_E (x : ℝ) : (starRingEnd ℂ) (E x) = E (-x) := by
  have hz : (starRingEnd ℂ) (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)
      = ((2 * Real.pi * (-x) : ℝ) : ℂ) * Complex.I := by
    rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  unfold E
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)
        = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [← Complex.exp_conj, hz]
  congr 1
  push_cast
  ring

/-- `‖S‖²` expanded as a full double sum over `A × A`. -/
theorem normSq_eq_double_sum (P : ℤ → ℤ) (A : Finset ℤ) (t : ℝ) :
    ‖S P A t‖ ^ 2 = ∑ n ∈ A, ∑ m ∈ A, E (t * ((P n : ℤ) - (P m : ℤ))) := by
  have hconjS : (starRingEnd ℂ) (S P A t)
      = ∑ n ∈ A, (starRingEnd ℂ) (E (t * (P n))) := by
    unfold S
    rw [map_sum]
  have hmul : S P A t * (starRingEnd ℂ) (S P A t)
      = ∑ n ∈ A, ∑ m ∈ A, E (t * (P n)) * (starRingEnd ℂ) (E (t * (P m))) := by
    rw [hconjS]
    unfold S
    rw [Finset.sum_mul_sum]
  have hterm : ∀ n m : ℤ, E (t * (P n)) * (starRingEnd ℂ) (E (t * (P m)))
      = E (t * ((P n : ℤ) - (P m : ℤ))) := by
    intro n m
    rw [conj_E]
    unfold E
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hdouble : S P A t * (starRingEnd ℂ) (S P A t)
      = ∑ n ∈ A, ∑ m ∈ A, E (t * ((P n : ℤ) - (P m : ℤ))) := by
    rw [hmul]
    exact Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun m _ => hterm n m))
  have hnorm : S P A t * (starRingEnd ℂ) (S P A t) = ((‖S P A t‖ : ℝ) : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  rw [← hnorm]
  exact hdouble

/-! ## 3. Reindexing the double sum by the difference `h = n - m` -/

/-- Reindexing lemma: a sum over `A × A` regrouped by the difference `h = n - m`.
The fibre over `h` is `{m ∈ A | m + h ∈ A}`, matched with `n = m + h`. -/
theorem sum_pair_sub (A : Finset ℤ) (f : ℤ × ℤ → ℂ) :
    ∑ x ∈ A ×ˢ A, f x
      = ∑ h ∈ (A - A), ∑ m ∈ A.filter (fun m => m + h ∈ A), f (m + h, m) := by
  -- Regroup `A × A` by `(n, m) ↦ (n - m, m)`, discarding the pairs whose fibre
  -- element `m + h` is not in `A`.
  have hbij : ∑ x ∈ A ×ˢ A, f x
      = ∑ p ∈ ((A - A) ×ˢ A).filter (fun p : ℤ × ℤ => p.2 + p.1 ∈ A),
          f (p.2 + p.1, p.2) := by
    refine Finset.sum_bij (fun x _ => (x.1 - x.2, x.2)) ?_ ?_ ?_ ?_
    · -- the image lands in the filtered product
      intro x hx
      rw [Finset.mem_product] at hx
      simp only [Finset.mem_filter, Finset.mem_product]
      obtain ⟨hx1, hx2⟩ := hx
      refine ⟨⟨?_, hx2⟩, ?_⟩
      · exact Finset.mem_sub.mpr ⟨x.1, hx1, x.2, hx2, rfl⟩
      · have h : x.2 + (x.1 - x.2) = x.1 := by ring
        rw [h]
        exact hx1
    · -- injective
      intro x1 _ x2 _ heq
      rw [Prod.mk.injEq] at heq
      obtain ⟨h1, h2⟩ := heq
      have h1' : x1.1 = x2.1 := by omega
      exact Prod.ext h1' h2
    · -- surjective onto the filtered product
      intro p hp
      rw [Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp
      refine ⟨(p.2 + p.1, p.2), ?_, ?_⟩
      · exact Finset.mem_product.mpr ⟨hp3, hp2⟩
      · refine Prod.ext ?_ ?_
        · ring
        · rfl
    · -- the summands agree
      intro x hx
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

/-- The Weyl double sum, regrouped by `h = n - m`. -/
theorem normSq_eq_shift_sum (P : ℤ → ℤ) (A : Finset ℤ) (t : ℝ) :
    ‖S P A t‖ ^ 2 = ∑ h ∈ (A - A), ∑ m ∈ A.filter (fun m => m + h ∈ A),
      E (t * ((P (m + h) : ℤ) - (P m : ℤ))) := by
  rw [normSq_eq_double_sum]
  have hprod : ∑ n ∈ A, ∑ m ∈ A, E (t * ((P n : ℤ) - (P m : ℤ)))
      = ∑ x ∈ A ×ˢ A, E (t * ((P x.1 : ℤ) - (P x.2 : ℤ))) :=
    (Finset.sum_product A A (fun x : ℤ × ℤ => E (t * ((P x.1 : ℤ) - (P x.2 : ℤ))))).symm
  rw [hprod]
  exact sum_pair_sub A (fun x : ℤ × ℤ => E (t * ((P x.1 : ℤ) - (P x.2 : ℤ))))

/-! ## 3. Modulus of the character and a first cubic bound -/

/-- The character has modulus one. -/
theorem E_norm (x : ℝ) : ‖E x‖ = 1 := by
  unfold E
  rw [Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)).re = 0 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)
          = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [hre, Real.exp_zero]

/-- First bound for the cubic Weyl sum: it reduces `‖S‖²` to the additive
energy `∑_h #(A ∩ (A - h))` of the index set.  (No arithmetic saving yet;
that needs Weyl's inequality, which Mathlib does not have.) -/
theorem normSq_cubic_le (A : Finset ℤ) (t : ℝ) :
    ‖S (fun n : ℤ => n ^ 3) A t‖ ^ 2
      ≤ ∑ h ∈ (A - A), ((A.filter (fun m => m + h ∈ A)).card : ℝ) := by
  have hsq : ‖S (fun n : ℤ => n ^ 3) A t‖ ^ 2
      = (∑ h ∈ (A - A), ∑ m ∈ A.filter (fun m => m + h ∈ A),
          E (t * (((m + h) ^ 3 : ℤ) - (m ^ 3 : ℤ)))).re := by
    have h := congrArg Complex.re (normSq_eq_shift_sum (fun n : ℤ => n ^ 3) A t)
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at h
    exact h
  rw [hsq]
  refine le_trans (Complex.re_le_norm _) (le_trans (norm_sum_le _ _) ?_)
  refine Finset.sum_le_sum (fun h _ => ?_)
  refine le_trans (norm_sum_le _ _) ?_
  simp [E_norm]

/-! ## 4. Powers of the character and the geometric-series bound -/

/-- Powers of the character: `(E t)^n = E (t * n)`. -/
theorem E_pow (t : ℝ) (n : ℕ) : (E t) ^ n = E (t * n) := by
  unfold E
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- The partial sums of the character, rewritten as a geometric series. -/
theorem geom_sum_E (t : ℝ) (N : ℕ) :
    ∑ n ∈ Finset.range N, E (t * n) = ∑ n ∈ Finset.range N, (E t) ^ n :=
  Finset.sum_congr rfl (fun n _ => (E_pow t n).symm)

/-- **Geometric-series bound.**  If `E t ≠ 1`, the partial sums of the geometric
progression `n ↦ e(t n)` are bounded by `2 / ‖E t - 1‖`, uniformly in `N`.
(For `N = 0` the left-hand side is `0`; the argument below covers it too, since
`geom_sum_mul` is valid for `N = 0`.) -/
theorem geom_sum_norm_le (t : ℝ) (N : ℕ) (ht : E t ≠ 1) :
    ‖∑ n ∈ Finset.range N, E (t * n)‖ ≤ 2 / ‖E t - 1‖ := by
  rw [geom_sum_E]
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

/-! ## 5. Triangle-inequality consequences of the shift reindexing -/

/-- **Triangle-inequality consequence** of the shift reindexing: the squared
modulus of the Weyl sum is at most the sum, over the differences `h`, of the
moduli of the individual shifted sums. -/
theorem normSq_le_sum_norm_shift (P : ℤ → ℤ) (A : Finset ℤ) (t : ℝ) :
    ‖S P A t‖ ^ 2
      ≤ ∑ h ∈ (A - A), ‖∑ m ∈ A.filter (fun m => m + h ∈ A),
          E (t * ((P (m + h) : ℤ) - (P m : ℤ)))‖ := by
  have h := congrArg Complex.re (normSq_eq_shift_sum P A t)
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at h
  rw [h]
  exact le_trans (Complex.re_le_norm _) (norm_sum_le _ _)

/-- **Cubic specialization** of the triangle-inequality bound, using
`(m + h)^3 - m^3 = h * (3m^2 + 3mh + h^2)`. -/
theorem normSq_cubic_shift_le (A : Finset ℤ) (t : ℝ) :
    ‖S (fun n : ℤ => n ^ 3) A t‖ ^ 2
      ≤ ∑ h ∈ (A - A), ‖∑ m ∈ A.filter (fun m => m + h ∈ A),
          E (t * (h * (3 * m ^ 2 + 3 * m * h + h ^ 2)))‖ := by
  refine le_trans (normSq_le_sum_norm_shift (fun n : ℤ => n ^ 3) A t) ?_
  refine Finset.sum_le_sum (fun h _ => ?_)
  refine le_of_eq (congrArg (fun z : ℂ => ‖z‖) ?_)
  refine Finset.sum_congr rfl (fun m _ => ?_)
  refine congrArg E (congrArg (fun z : ℝ => t * z) ?_)
  push_cast
  ring

/-! ## 6. Lipschitz bound for the character at `1` -/

/-- **Lipschitz bound.**  `‖E t - 1‖ ≤ 2 π ‖t‖`, i.e. `|e(t) - 1| ≤ 2π|t|`.
This is the sharp first-order bound: for `θ = 2πt` one has
`|e^{iθ} - 1| = 2|sin(θ/2)| = 2|sin(πt)| ≤ 2π|t|`. -/
theorem norm_E_sub_one_le (t : ℝ) : ‖E t - 1‖ ≤ 2 * Real.pi * ‖t‖ := by
  -- Phase form: `E t = exp(↑θ * I)` with `θ = 2πt`.
  have hE : E t = Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
    unfold E
    congr 1
    push_cast
    ring
  -- Real and imaginary parts.
  have hsub : E t - 1 = ((Real.cos (2 * Real.pi * t) - 1 : ℝ) : ℂ)
      + ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ) * Complex.I := by
    rw [hE, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  -- Squared modulus, via `cos² + sin² = 1`.
  have hsq : ‖E t - 1‖ ^ 2 = 2 - 2 * Real.cos (2 * Real.pi * t) := by
    rw [Complex.sq_norm, hsub, Complex.normSq_add_mul_I]
    nlinarith [Real.cos_sq_add_sin_sq (2 * Real.pi * t)]
  -- Double-angle: `2 - 2cos(2x) = 4 sin(x)^2`.
  have hcos2 : Real.cos (2 * Real.pi * t) = 2 * Real.cos (Real.pi * t) ^ 2 - 1 := by
    have h : 2 * Real.pi * t = 2 * (Real.pi * t) := by ring
    rw [h, Real.cos_two_mul]
  have hhalf : 2 - 2 * Real.cos (2 * Real.pi * t) = 4 * Real.sin (Real.pi * t) ^ 2 := by
    rw [hcos2]
    nlinarith [Real.sin_sq (Real.pi * t)]
  -- Hence `‖E t - 1‖ = 2 |sin(πt)|`.
  have hnorm : ‖E t - 1‖ = 2 * |Real.sin (Real.pi * t)| := by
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
  -- `|sin y| ≤ |y|` finishes.
  rw [hnorm, Real.norm_eq_abs]
  have hsin : |Real.sin (Real.pi * t)| ≤ Real.pi * |t| := by
    calc |Real.sin (Real.pi * t)| ≤ |Real.pi * t| := Real.abs_sin_le_abs
      _ = Real.pi * |t| := by rw [abs_mul, abs_of_nonneg Real.pi_nonneg]
  linarith

end HuaWeyl
