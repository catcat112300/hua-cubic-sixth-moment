/-
# Fourth moment of the cubic Weyl sum, bounded by `C · N^η · |A|²`

Line A, level 8 (Hua eighth-moment), eighth-moment counting step.

For `S(t) = ∑_{a ∈ A} E(f(a) t)` with `E(x) = exp(2πix)` and `f(n) = n³`:

  `∫₀¹ ‖S(t)‖⁴ dt = #{((y₁,y₂),(z₁,z₂)) ∈ (A²)² : y₁³ + y₂³ = z₁³ + z₂³}`.

The collision set is counted by the divisor bound: after the involution
`((y₁,y₂),(z₁,z₂)) ↦ ((y₁,z₁),(z₂,y₂))` the condition becomes
`z₂³ − y₂³ = z₁³ − y₁³`, i.e. fibres of `δ(x,y) := x³ − y³`; each fibre
`{(y₁,y₂) ∈ A² : δ(y₁,y₂) = D}` with `D ≠ 0` has `≤ τ(|D|)` elements
(`ModuleCubicDiv`), the `D = 0` fibre is the diagonal `|A|`, and
`τ(|D|) ≤ C · |D|^(η/3) ≤ C · N^η` by the subpolynomial divisor bound
(`ModuleDivBound`, applied with `η/3`, using `|D| ≤ N³`).
Total: `|A|² + C·N^η·|A|² ≤ N^η·|A|² + C·N^η·|A|² = (1+C)·N^η·|A|²`.
-/
import Mathlib

open scoped BigOperators ComplexConjugate Interval
open Finset MeasureTheory Nat Real

namespace HuaI4

/-! ## Part 1: the additive character and the Weyl sum (from `ModuleMoment6.lean`) -/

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

/-- The Weyl sum `S(t) = ∑_{a ∈ A} E(f(a) t)`. -/
noncomputable def goldbachSum (f : ℤ → ℤ) (A : Finset ℤ) (t : ℝ) : ℂ :=
  ∑ a ∈ A, E ((f a : ℝ) * t)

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

/-! ## Part 2: the fourth moment as a collision count (m = 2 specialization) -/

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

/-! ## Part 3: counting solutions of `u³ − v³ = D` (from `ModuleCubicDiv.lean`) -/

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

/-! ## Part 5: the divisor function is sub-polynomial (from `ModuleDivBound.lean`) -/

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

/-! ## Part 6: the main theorem -/

/-- **The fourth moment of the cubic Weyl sum is `≤ C · N^η · |A|²`.** -/
theorem exists_fourth_moment_le (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (A : Finset ℤ) (N : ℕ),
      (∀ a ∈ A, 1 ≤ a ∧ a ≤ (N : ℝ)) →
      ∫ t in (0:ℝ)..1, ‖HuaI4.goldbachSum (fun n : ℤ => n ^ 3) A t‖ ^ 4
        ≤ C * (N : ℝ) ^ η * (A.card : ℝ) ^ 2 := by
  obtain ⟨Cd, hCd0, hCd⟩ := exists_card_divisors_le_rpow (η / 3) (by linarith)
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

end HuaI4

