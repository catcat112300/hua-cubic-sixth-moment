/-
  ModuleAssembly.lean

  Self-contained assembly lemma: square the first-level bound
  `‖S‖² ≤ Σ_{h ∈ A-A} ‖T_h‖` and apply Cauchy–Schwarz to get
  `‖S‖⁴ ≤ #(A-A) · Σ_{h ∈ A-A} ‖T_h‖²`.

  Definitions and the first-level lemmas are copied verbatim from
  `ModuleWeyl2.lean` (text copy, no import). Pure Mathlib: no sorry,
  no native_decide, no extra axioms.
-/
import Mathlib

open Finset
open scoped Pointwise

namespace HuaModules

/-! ## 1. Cubic difference identities over `ℤ` (copied from ModuleWeyl2) -/

theorem cubic_diff (n m : ℤ) : n ^ 3 - m ^ 3 = (n - m) * (n ^ 2 + n * m + m ^ 2) := by
  ring

theorem cubic_shift (n h : ℤ) : (n + h) ^ 3 - n ^ 3 = h * (3 * n ^ 2 + 3 * n * h + h ^ 2) := by
  rw [cubic_diff (n + h) n]
  have hsub : n + h - n = h := by ring
  rw [hsub]
  ring

/-! ## 2. The exponential phase and the Weyl sum (copied) -/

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

/-! ## 3. Reindexing the double sum by the difference `h = n - m` (copied) -/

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

/-! ## 4. Modulus of the character (copied) -/

/-- The character has modulus one. -/
theorem E_norm (x : ℝ) : ‖E x‖ = 1 := by
  unfold E
  rw [Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)).re = 0 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)
          = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [hre, Real.exp_zero]

/-! ## 5. First-level bounds (copied) -/

/-- **Triangle-inequality consequence** of the shift reindexing. -/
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

/-! ## 6. The shifted sums `T_h` and the assembly lemma -/

/-- The shifted sum `T_h = ∑_{m ∈ A, m+h ∈ A} e(t · h(3m² + 3mh + h²))`,
with `h, m` cast to `ℝ` inside the phase (the spelling used in `norm_four_le`). -/
noncomputable def T (A : Finset ℤ) (t : ℝ) (h : ℤ) : ℂ :=
  ∑ m ∈ A.filter (fun m => m + h ∈ A),
    E (t * ((h : ℝ) * (3 * (m : ℝ) ^ 2 + 3 * (m : ℝ) * (h : ℝ) + (h : ℝ) ^ 2)))

/-- The integer-polynomial form of `T_h` appearing in `normSq_cubic_shift_le`
equals the real-cast form used in `norm_four_le`. -/
theorem T_eq (A : Finset ℤ) (t : ℝ) (h : ℤ) :
    (∑ m ∈ A.filter (fun m => m + h ∈ A),
        E (t * (h * (3 * m ^ 2 + 3 * m * h + h ^ 2)))) = T A t h := by
  refine Finset.sum_congr rfl (fun m _ => congrArg E (congrArg (fun z : ℝ => t * z) ?_))
  ring

/-- **Assembly lemma.**  Squaring `‖S‖² ≤ Σ_{h ∈ A-A} ‖T_h‖` (whose `h = 0`
term is present since `0 ∈ A - A`) and applying Cauchy–Schwarz to
`Σ_h ‖T_h‖` gives `‖S‖⁴ ≤ #(A-A) · Σ_h ‖T_h‖²`. -/
theorem norm_four_le (A : Finset ℤ) (t : ℝ) :
    ‖S (fun n : ℤ => n ^ 3) A t‖ ^ 4
      ≤ ((A - A).card : ℝ) *
          ∑ h ∈ (A - A),
            ‖∑ m ∈ A.filter (fun m => m + h ∈ A),
                E (t * ((h : ℝ) * (3 * (m : ℝ) ^ 2 + 3 * (m : ℝ) * (h : ℝ) + (h : ℝ) ^ 2)))‖ ^ 2 := by
  set s : Finset ℤ := A - A
  -- Step 1: ‖S‖² ≤ Σ_{h ∈ s} ‖T h‖
  have h1 : ‖S (fun n : ℤ => n ^ 3) A t‖ ^ 2 ≤ ∑ h ∈ s, ‖T A t h‖ := by
    refine le_trans (normSq_cubic_shift_le A t) ?_
    refine Finset.sum_le_sum (fun h _ => ?_)
    show ‖∑ m ∈ A.filter (fun m => m + h ∈ A),
        E (t * (h * (3 * m ^ 2 + 3 * m * h + h ^ 2)))‖ ≤ ‖T A t h‖
    rw [T_eq A t h]
  -- Step 2: square both sides (left-hand side is nonnegative);
  -- `pow_le_pow_of_le_left` is spelled differently in this Mathlib, so the
  -- squaring is done with two `mul_le_mul_of_nonneg` steps.
  have hsqS : 0 ≤ ‖S (fun n : ℤ => n ^ 3) A t‖ ^ 2 := by positivity
  have hsumT : 0 ≤ ∑ h ∈ s, ‖T A t h‖ := by positivity
  have h2 : ‖S (fun n : ℤ => n ^ 3) A t‖ ^ 4 ≤ (∑ h ∈ s, ‖T A t h‖) ^ 2 := by
    calc ‖S (fun n : ℤ => n ^ 3) A t‖ ^ 4
        = (‖S (fun n : ℤ => n ^ 3) A t‖ ^ 2) * ‖S (fun n : ℤ => n ^ 3) A t‖ ^ 2 := by ring
      _ ≤ (‖S (fun n : ℤ => n ^ 3) A t‖ ^ 2) * ∑ h ∈ s, ‖T A t h‖ :=
          mul_le_mul_of_nonneg_left h1 hsqS
      _ ≤ (∑ h ∈ s, ‖T A t h‖) * ∑ h ∈ s, ‖T A t h‖ :=
          mul_le_mul_of_nonneg_right h1 hsumT
      _ = (∑ h ∈ s, ‖T A t h‖) ^ 2 := by ring
  -- Step 3: Cauchy–Schwarz: (Σ ‖T‖)² ≤ #s · Σ ‖T‖²
  have h3 : (∑ h ∈ s, ‖T A t h‖) ^ 2 ≤ (s.card : ℝ) * ∑ h ∈ s, ‖T A t h‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  exact h2.trans h3

end HuaModules

