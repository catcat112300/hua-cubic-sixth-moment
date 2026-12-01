/-
  ModuleWeyl7.lean — assemble the `|S|⁴` Weyl-type bound.

  Self-contained (imports Mathlib only).  Sections 1–4 copy
  `ModuleWeyl6.lean` (generalised from `Icc 1 N` to `Icc a b`),
  sections 6–7 copy `ModuleAssembly.lean` verbatim.  No sorry.

  Deliverables:
  * `normSq_cubic_shift_le_Icc`  (task 1)
  * `norm_four_cubic_weyl_le`    (task 2)
-/
import Mathlib

open scoped Pointwise

noncomputable section

namespace HuaModules

/-! ## 1. The character `E` (copied from `ModuleWeyl6.lean`) -/

/-- The additive character `t ↦ e^{2πit}`. -/
noncomputable def E (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

theorem E_add (x y : ℝ) : E (x + y) = E x * E y := by
  unfold E
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem E_norm (t : ℝ) : ‖E t‖ = 1 := by
  unfold E
  rw [Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)).re = 0 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)
          = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    rw [Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [hre, Real.exp_zero]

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

/-! ## 2. Geometric sums over integer intervals (copied from `ModuleWeyl6.lean`) -/

/-- Telescoping: `(r - 1) · ∑_{m ∈ Icc a (a+n)} r^m = r^{a+n+1} - r^a`. -/
theorem geom_zpow_Icc_right (r : ℂ) (hr : r ≠ 0) (a : ℤ) : ∀ n : ℕ,
    (r - 1) * ∑ m ∈ Finset.Icc a (a + (n : ℤ)), r ^ (m : ℤ)
      = r ^ (a + (n : ℤ) + 1) - r ^ a := by
  intro n
  induction n with
  | zero =>
      simp only [Nat.cast_zero, add_zero, Finset.Icc_self, Finset.sum_singleton]
      rw [zpow_add₀ hr, zpow_one]
      ring
  | succ n ih =>
      have hI : Finset.Icc a (a + ((n + 1 : ℕ) : ℤ))
          = insert (a + (n : ℤ) + 1) (Finset.Icc a (a + (n : ℤ))) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_insert]
        push_cast
        constructor
        · omega
        · omega
      have hnm : ¬(a + (n : ℤ) + 1 ∈ Finset.Icc a (a + (n : ℤ))) := by
        simp only [Finset.mem_Icc]
        omega
      have he : (a + ((n + 1 : ℕ) : ℤ) + 1 : ℤ) = a + (n : ℤ) + 1 + 1 := by
        push_cast
        ring
      rw [hI, Finset.sum_insert hnm, mul_add, ih, he]
      have hz : r ^ (a + (n : ℤ) + 1 + 1) = r ^ (a + (n : ℤ) + 1) * r := by
        rw [show (a + (n : ℤ) + 1 + 1 : ℤ) = (a + (n : ℤ) + 1) + 1 by ring,
          zpow_add₀ hr, zpow_one]
      rw [hz]
      ring

/-- **Geometric-series bound over `Icc a b ⊆ ℤ`.**  If `E c ≠ 1`,
`‖∑_{m ∈ Icc a b} e(c m)‖ ≤ 2 / ‖E c - 1‖`, uniformly in `a`, `b`. -/
theorem geom_sum_Icc_norm_le (c : ℝ) (a b : ℤ) (hc : E c ≠ 1) :
    ‖∑ m ∈ Finset.Icc a b, E (c * (m : ℝ))‖ ≤ 2 / ‖E c - 1‖ := by
  by_cases hab : a ≤ b
  · have hr : E c ≠ 0 := by unfold E; exact Complex.exp_ne_zero _
    have hEz : ∀ m : ℤ, E (c * (m : ℝ)) = (E c) ^ (m : ℤ) := by
      intro m
      unfold E
      rw [← Complex.exp_int_mul]
      congr 1
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun m _ => hEz m)]
    have hgeom : (E c - 1) * ∑ m ∈ Finset.Icc a b, (E c) ^ (m : ℤ)
        = (E c) ^ (b + 1) - (E c) ^ a := by
      set n : ℕ := (b - a).natAbs
      have hba : a + (n : ℤ) = b := by
        show a + ((b - a).natAbs : ℤ) = b
        rw [Int.natAbs_of_nonneg] <;> omega
      have key := geom_zpow_Icc_right (E c) hr a n
      rw [hba] at key
      exact key
    have hden : 0 < ‖E c - 1‖ := by
      rw [norm_pos_iff]
      exact sub_ne_zero.mpr hc
    rw [le_div_iff₀ hden, mul_comm, ← norm_mul, hgeom]
    calc ‖(E c) ^ (b + 1) - (E c) ^ a‖ ≤ ‖(E c) ^ (b + 1)‖ + ‖(E c) ^ a‖ := norm_sub_le _ _
      _ = 2 := by
        simp only [norm_zpow, E_norm]
        simp [one_zpow]
        norm_num
  · rw [Finset.Icc_eq_empty (by omega : ¬ a ≤ b), Finset.sum_empty, norm_zero]
    exact div_nonneg (by norm_num) (norm_nonneg _)

/-! ## 3. `weylMin` and its monotonicity -/

/-- `min N (2 / ‖E c - 1‖)`, except at the resonance `E c = 1` where the geometric
sum degenerates and the trivial length bound `N` is the correct one. -/
def weylMin (N c : ℝ) : ℝ := if E c = 1 then N else min N (2 / ‖E c - 1‖)

theorem weylMin_le (N c : ℝ) : weylMin N c ≤ N := by
  unfold weylMin
  split
  · exact le_refl _
  · exact min_le_left _ _

theorem weylMin_nonneg (M c : ℝ) (hM : 0 ≤ M) : 0 ≤ weylMin M c := by
  by_cases hc : E c = 1
  · simp only [weylMin, if_pos hc]
    exact hM
  · simp only [weylMin, if_neg hc]
    refine le_min hM ?_
    exact div_nonneg (by norm_num) (norm_nonneg _)

/-- `weylMin` is monotone in its length parameter. -/
theorem weylMin_mono_left (M₁ M₂ c : ℝ) (hM : M₁ ≤ M₂) : weylMin M₁ c ≤ weylMin M₂ c := by
  by_cases hc : E c = 1
  · simp only [weylMin, if_pos hc]
    exact hM
  · simp only [weylMin, if_neg hc]
    exact min_le_min hM (le_refl _)

/-! ## 4. Double-sum regrouping and interval arithmetic -/

/-- Regrouping of `A × A` by the difference `k = n - m`; the fibre over `k` is
`{m ∈ A | m + k ∈ A}`. -/
theorem sum_pair_sub (A : Finset ℤ) (f : ℤ × ℤ → ℂ) :
    ∑ x ∈ A ×ˢ A, f x
      = ∑ h ∈ (A - A), ∑ m ∈ A.filter (fun m => m + h ∈ A), f (m + h, m) := by
  have hbij : ∑ x ∈ A ×ˢ A, f x
      = ∑ p ∈ ((A - A) ×ˢ A).filter (fun p : ℤ × ℤ => p.2 + p.1 ∈ A),
          f (p.2 + p.1, p.2) := by
    refine Finset.sum_bij (fun x _ => (x.1 - x.2, x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_product] at hx
      simp only [Finset.mem_filter, Finset.mem_product]
      obtain ⟨hx1, hx2⟩ := hx
      refine ⟨⟨?_, hx2⟩, ?_⟩
      · exact Finset.mem_sub.mpr ⟨x.1, hx1, x.2, hx2, rfl⟩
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

theorem Icc_sub_Icc_eq (N : ℕ) :
    Finset.Icc (1 : ℤ) (N : ℤ) - Finset.Icc (1 : ℤ) (N : ℤ)
      = Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1) := by
  ext k
  constructor
  · intro hk
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hk
    simp only [Finset.mem_Icc] at ha hb
    simp only [Finset.mem_Icc]
    omega
  · intro hk
    simp only [Finset.mem_Icc] at hk
    refine Finset.mem_sub.mpr ⟨max 1 (k + 1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      max 1 (k + 1) - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩

/-- `Icc a b - Icc a b = Icc (-(b-a)) (b-a)` for any interval `a ≤ b`. -/
theorem Icc_sub_Icc_eq_Icc (a b : ℤ) (hab : a ≤ b) :
    Finset.Icc a b - Finset.Icc a b = Finset.Icc (-(b - a)) (b - a) := by
  ext k
  simp only [Finset.mem_sub, Finset.mem_Icc]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, y, ⟨hy1, hy2⟩, rfl⟩
    omega
  · intro hk
    refine ⟨max a (a + k), ⟨by omega, by omega⟩, max a (a + k) - k, ⟨by omega, by omega⟩,
      by ring⟩

/-- The fibre `{m ∈ Icc a b | m + k ∈ Icc a b}` is the interval
`Icc (max a (a-k)) (min b (b-k))` (possibly empty). -/
theorem fibre_eq_Icc_gen (a b k : ℤ) :
    (Finset.Icc a b).filter (fun m => m + k ∈ Finset.Icc a b)
      = Finset.Icc (max a (a - k)) (min b (b - k)) := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by omega, by omega⟩, by omega⟩

/-- `((Icc a b).card : ℝ) = (b - a + 1 : ℝ)` for `a ≤ b`. -/
theorem card_Icc_real (a b : ℤ) (hab : a ≤ b) :
    ((Finset.Icc a b).card : ℝ) = ((b - a + 1 : ℤ) : ℝ) := by
  have h := Int.card_Icc_of_le a b (by omega : a ≤ b + 1)
  rw [show (b + 1 - a : ℤ) = b - a + 1 by ring] at h
  exact_mod_cast h

/-! ## 5. Fibre bounds over `Icc a b` -/

/-- Trivial bound: every fibre sum over `Icc a b` has norm at most `b - a + 1`. -/
theorem fibre_sum_le_card_Icc (c : ℝ) (a b : ℤ) (hab : a ≤ b) (k : ℤ) :
    ‖∑ m ∈ (Finset.Icc a b).filter (fun m => m + k ∈ Finset.Icc a b),
        E (c * (m : ℝ))‖
      ≤ ((b - a + 1 : ℤ) : ℝ) := by
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans (Finset.sum_le_sum (fun m _ => (E_norm _).le)) ?_
  have hsum : ∑ m ∈ (Finset.Icc a b).filter (fun m => m + k ∈ Finset.Icc a b), (1 : ℝ)
      = ((Finset.Icc a b).filter (fun m => m + k ∈ Finset.Icc a b)).card := by
    simp [Finset.sum_const]
  have hle : ((Finset.Icc a b).filter (fun m => m + k ∈ Finset.Icc a b)).card
      ≤ (Finset.Icc a b).card := Finset.card_filter_le _ _
  rw [hsum]
  refine le_trans (Nat.cast_le.mpr hle) ?_
  exact (card_Icc_real a b hab).le

/-- Fibre bound: `‖∑_{m ∈ fibre k} e(6hkt·m)‖ ≤ weylMin (b-a+1) (6hkt)`. -/
theorem fibre_sum_norm_le_Icc (h : ℤ) (t : ℝ) (a b : ℤ) (hab : a ≤ b) (k : ℤ) :
    ‖∑ m ∈ (Finset.Icc a b).filter (fun m => m + k ∈ Finset.Icc a b),
        E (6 * (h : ℝ) * (k : ℝ) * t * (m : ℝ))‖
      ≤ weylMin ((b - a + 1 : ℤ) : ℝ) (6 * (h : ℝ) * (k : ℝ) * t) := by
  unfold weylMin
  split
  · exact fibre_sum_le_card_Icc _ a b hab k
  · refine le_min (fibre_sum_le_card_Icc _ a b hab k) ?_
    rw [fibre_eq_Icc_gen a b k]
    refine geom_sum_Icc_norm_le _ _ _ ?_
    assumption

/-! ## 6. The phase computation over `ℝ` (copied from `ModuleWeyl6.lean`) -/

theorem phi_shift (h : ℤ) (t : ℝ) (k m : ℤ) :
    t * ((h : ℝ) * (3 * ((m + k : ℤ) : ℝ) ^ 2 + 3 * ((m + k : ℤ) : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))
      - t * ((h : ℝ) * (3 * (m : ℝ) ^ 2 + 3 * (m : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))
    = 6 * (h : ℝ) * (k : ℝ) * t * (m : ℝ)
        + 3 * (h : ℝ) * (k : ℝ) * t * ((k : ℝ) + (h : ℝ)) := by
  push_cast
  ring

/-- Per-difference bound over `Icc a b`: the norm of the `k`-fibre sum of phase
differences is at most `weylMin (b-a+1) (6hkt)`. -/
theorem fibre_sum_phase_le_Icc (h : ℤ) (t : ℝ) (a b : ℤ) (hab : a ≤ b) (k : ℤ) :
    ‖∑ m ∈ (Finset.Icc a b).filter (fun m => m + k ∈ Finset.Icc a b),
        E (t * ((h : ℝ) * (3 * (((m : ℤ) + k : ℤ) : ℝ) ^ 2
            + 3 * (((m : ℤ) + k : ℤ) : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))
          - t * ((h : ℝ) * (3 * (m : ℝ) ^ 2 + 3 * (m : ℝ) * (h : ℝ) + (h : ℝ) ^ 2)))‖
      ≤ weylMin ((b - a + 1 : ℤ) : ℝ) (6 * (h : ℝ) * (k : ℝ) * t) := by
  refine le_trans ?_ (fibre_sum_norm_le_Icc h t a b hab k)
  have hsum : ∑ m ∈ (Finset.Icc a b).filter (fun m => m + k ∈ Finset.Icc a b),
        E (t * ((h : ℝ) * (3 * (((m : ℤ) + k : ℤ) : ℝ) ^ 2
            + 3 * (((m : ℤ) + k : ℤ) : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))
          - t * ((h : ℝ) * (3 * (m : ℝ) ^ 2 + 3 * (m : ℝ) * (h : ℝ) + (h : ℝ) ^ 2)))
      = ∑ m ∈ (Finset.Icc a b).filter (fun m => m + k ∈ Finset.Icc a b),
          E (6 * (h : ℝ) * (k : ℝ) * t * (m : ℝ)
            + 3 * (h : ℝ) * (k : ℝ) * t * ((k : ℝ) + (h : ℝ))) :=
    Finset.sum_congr rfl (fun m _ => by rw [phi_shift h t k m])
  have hfac : ∑ m ∈ (Finset.Icc a b).filter (fun m => m + k ∈ Finset.Icc a b),
        E (6 * (h : ℝ) * (k : ℝ) * t * (m : ℝ)
          + 3 * (h : ℝ) * (k : ℝ) * t * ((k : ℝ) + (h : ℝ)))
      = E (3 * (h : ℝ) * (k : ℝ) * t * ((k : ℝ) + (h : ℝ)))
          * ∑ m ∈ (Finset.Icc a b).filter (fun m => m + k ∈ Finset.Icc a b),
              E (6 * (h : ℝ) * (k : ℝ) * t * (m : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun m _ => (E_add _ _).trans (mul_comm _ _))
  rw [hsum, hfac, norm_mul, E_norm, one_mul]

/-! ## 7. Task 1: the interval version of `normSq_cubic_shift_le` -/

/-- **Task 1.**  `ModuleWeyl6.normSq_cubic_shift_le` generalised from `Icc 1 N`
to an arbitrary integer interval `Icc a b` (`a ≤ b`): the squared norm of the
shifted cubic sum is at most `(b - a + 1) + ∑_{k ∈ Icc (-(b-a)) (b-a) \ {0}}
weylMin (b-a+1) (6hkt)`. -/
theorem normSq_cubic_shift_le_Icc (h : ℤ) (t : ℝ) (a b : ℤ) (hab : a ≤ b) :
    ‖∑ m ∈ Finset.Icc a b,
        E (t * ((h : ℝ) * (3 * (m : ℝ) ^ 2 + 3 * (m : ℝ) * (h : ℝ) + (h : ℝ) ^ 2)))‖ ^ 2
      ≤ ((b - a + 1 : ℤ) : ℝ) +
          ∑ k ∈ (Finset.Icc (-(b - a)) (b - a)).erase 0,
            weylMin ((b - a + 1 : ℤ) : ℝ) (6 * (h : ℝ) * (k : ℝ) * t) := by
  set A : Finset ℤ := Finset.Icc a b with hA
  set S : ℂ := ∑ m ∈ A,
      E (t * ((h : ℝ) * (3 * (m : ℝ) ^ 2 + 3 * (m : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))) with hS
  have hstarN : ‖(starRingEnd ℂ) S‖ = ‖S‖ := by simp
  have h1 : S * (starRingEnd ℂ) S
      = ∑ m1 ∈ A, ∑ m2 ∈ A,
          E (t * ((h : ℝ) * (3 * (m1 : ℝ) ^ 2 + 3 * (m1 : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))
            - t * ((h : ℝ) * (3 * (m2 : ℝ) ^ 2 + 3 * (m2 : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))) := by
    rw [hS, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun m1 _ => Finset.sum_congr rfl (fun m2 _ => ?_))
    rw [conj_E, ← E_add]
    rw [sub_eq_add_neg]
  have hnorm : S * (starRingEnd ℂ) S = ((‖S‖ : ℝ) : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have h2 : ‖S‖ ^ 2 = ‖S * (starRingEnd ℂ) S‖ := by
    rw [pow_two, norm_mul, hstarN]
  have h3 : ∑ m1 ∈ A, ∑ m2 ∈ A,
        E (t * ((h : ℝ) * (3 * (m1 : ℝ) ^ 2 + 3 * (m1 : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))
          - t * ((h : ℝ) * (3 * (m2 : ℝ) ^ 2 + 3 * (m2 : ℝ) * (h : ℝ) + (h : ℝ) ^ 2)))
      = ∑ x ∈ A ×ˢ A,
          E (t * ((h : ℝ) * (3 * (x.1 : ℝ) ^ 2 + 3 * (x.1 : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))
            - t * ((h : ℝ) * (3 * (x.2 : ℝ) ^ 2 + 3 * (x.2 : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))) :=
    ((Finset.sum_product A A (fun x : ℤ × ℤ =>
        E (t * ((h : ℝ) * (3 * (x.1 : ℝ) ^ 2 + 3 * (x.1 : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))
          - t * ((h : ℝ) * (3 * (x.2 : ℝ) ^ 2 + 3 * (x.2 : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))))).symm)
  have h4 : ∑ x ∈ A ×ˢ A,
        E (t * ((h : ℝ) * (3 * (x.1 : ℝ) ^ 2 + 3 * (x.1 : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))
          - t * ((h : ℝ) * (3 * (x.2 : ℝ) ^ 2 + 3 * (x.2 : ℝ) * (h : ℝ) + (h : ℝ) ^ 2)))
      = ∑ k ∈ A - A, ∑ m ∈ A.filter (fun m => m + k ∈ A),
          E (t * ((h : ℝ) * (3 * ((m + k : ℤ) : ℝ) ^ 2
              + 3 * ((m + k : ℤ) : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))
            - t * ((h : ℝ) * (3 * (m : ℝ) ^ 2 + 3 * (m : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))) :=
    sum_pair_sub A (fun x : ℤ × ℤ =>
      E (t * ((h : ℝ) * (3 * (x.1 : ℝ) ^ 2 + 3 * (x.1 : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))
        - t * ((h : ℝ) * (3 * (x.2 : ℝ) ^ 2 + 3 * (x.2 : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))))
  have h5 : A - A = Finset.Icc (-(b - a)) (b - a) := by
    rw [hA]
    exact Icc_sub_Icc_eq_Icc a b hab
  have hD : ∑ m1 ∈ A, ∑ m2 ∈ A,
        E (t * ((h : ℝ) * (3 * (m1 : ℝ) ^ 2 + 3 * (m1 : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))
          - t * ((h : ℝ) * (3 * (m2 : ℝ) ^ 2 + 3 * (m2 : ℝ) * (h : ℝ) + (h : ℝ) ^ 2)))
      = ∑ k ∈ Finset.Icc (-(b - a)) (b - a),
          ∑ m ∈ A.filter (fun m => m + k ∈ A),
            E (t * ((h : ℝ) * (3 * ((m + k : ℤ) : ℝ) ^ 2
                + 3 * ((m + k : ℤ) : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))
              - t * ((h : ℝ) * (3 * (m : ℝ) ^ 2 + 3 * (m : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))) := by
    rw [h3, h4, h5]
  show ‖S‖ ^ 2 ≤
    ((b - a + 1 : ℤ) : ℝ) +
      ∑ k ∈ (Finset.Icc (-(b - a)) (b - a)).erase 0,
        weylMin ((b - a + 1 : ℤ) : ℝ) (6 * (h : ℝ) * (k : ℝ) * t)
  rw [h2, h1, hD]
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans (Finset.sum_le_sum (fun k _ => fibre_sum_phase_le_Icc h t a b hab k)) ?_
  · have h0 : (0 : ℤ) ∈ Finset.Icc (-(b - a)) (b - a) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.sum_erase_add _ _ h0, add_comm]
    exact add_le_add (weylMin_le _ _) (le_refl _)

/-! ## 7b. Assembly lemmas (copied verbatim from `ModuleAssembly.lean`) -/

/-- The Weyl sum `∑_{n ∈ A} e(t P(n))`. -/
noncomputable def S (P : ℤ → ℤ) (A : Finset ℤ) (t : ℝ) : ℂ := ∑ n ∈ A, E (t * (P n))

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
theorem normSq_cubic_shift_le_A (A : Finset ℤ) (t : ℝ) :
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

/-- The shifted sum `T_h`, real-cast spelling. -/
noncomputable def T (A : Finset ℤ) (t : ℝ) (h : ℤ) : ℂ :=
  ∑ m ∈ A.filter (fun m => m + h ∈ A),
    E (t * ((h : ℝ) * (3 * (m : ℝ) ^ 2 + 3 * (m : ℝ) * (h : ℝ) + (h : ℝ) ^ 2)))

/-- The integer-polynomial form of `T_h` equals the real-cast form. -/
theorem T_eq (A : Finset ℤ) (t : ℝ) (h : ℤ) :
    (∑ m ∈ A.filter (fun m => m + h ∈ A),
        E (t * (h * (3 * m ^ 2 + 3 * m * h + h ^ 2)))) = T A t h := by
  refine Finset.sum_congr rfl (fun m _ => congrArg E (congrArg (fun z : ℝ => t * z) ?_))
  ring

/-- **Assembly lemma.**  `‖S‖⁴ ≤ #(A-A) · Σ_{h ∈ A-A} ‖T_h‖²`. -/
theorem norm_four_le (A : Finset ℤ) (t : ℝ) :
    ‖S (fun n : ℤ => n ^ 3) A t‖ ^ 4
      ≤ ((A - A).card : ℝ) *
          ∑ h ∈ (A - A),
            ‖∑ m ∈ A.filter (fun m => m + h ∈ A),
                E (t * ((h : ℝ) * (3 * (m : ℝ) ^ 2 + 3 * (m : ℝ) * (h : ℝ) + (h : ℝ) ^ 2)))‖ ^ 2 := by
  set s : Finset ℤ := A - A
  have h1 : ‖S (fun n : ℤ => n ^ 3) A t‖ ^ 2 ≤ ∑ h ∈ s, ‖T A t h‖ := by
    refine le_trans (normSq_cubic_shift_le_A A t) ?_
    refine Finset.sum_le_sum (fun h _ => ?_)
    show ‖∑ m ∈ A.filter (fun m => m + h ∈ A),
        E (t * (h * (3 * m ^ 2 + 3 * m * h + h ^ 2)))‖ ≤ ‖T A t h‖
    rw [T_eq A t h]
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
  have h3 : (∑ h ∈ s, ‖T A t h‖) ^ 2 ≤ (s.card : ℝ) * ∑ h ∈ s, ‖T A t h‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  exact h2.trans h3

/-! ## 8. Task 2: the `|S|⁴` Weyl-type bound over `Icc 1 N` -/

/-- Per-difference bound specialised to `A = Icc 1 N`: the fibre of `h` is the
interval `Icc (max 1 (1-h)) (min N (N-h))` of length `≤ N`, so `‖T_h‖²` is at
most `N + ∑_{k ∈ Icc (-N+1) (N-1) \ {0}} weylMin N (6hkt)`. -/
theorem fibre_normSq_le (h : ℤ) (t : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ‖∑ m ∈ (Finset.Icc (1 : ℤ) (N : ℤ)).filter (fun m => m + h ∈ Finset.Icc (1 : ℤ) (N : ℤ)),
        E (t * ((h : ℝ) * (3 * (m : ℝ) ^ 2 + 3 * (m : ℝ) * (h : ℝ) + (h : ℝ) ^ 2)))‖ ^ 2
      ≤ (N : ℝ) +
          ∑ k ∈ (Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)).erase 0,
            weylMin (N : ℝ) (6 * (h : ℝ) * (k : ℝ) * t) := by
  by_cases hab : max 1 (1 - h) ≤ min (N : ℤ) ((N : ℤ) - h)
  · have hlen : ((min (N : ℤ) ((N : ℤ) - h) - max 1 (1 - h) + 1 : ℤ) : ℝ) ≤ (N : ℝ) :=
      by exact_mod_cast (by omega : (min (N : ℤ) ((N : ℤ) - h) - max 1 (1 - h) + 1 : ℤ) ≤ (N : ℤ))
    have hle := normSq_cubic_shift_le_Icc h t (max 1 (1 - h)) (min (N : ℤ) ((N : ℤ) - h)) hab
    rw [fibre_eq_Icc_gen (1 : ℤ) (N : ℤ) h]
    refine le_trans hle (add_le_add hlen ?_)
    refine le_trans (Finset.sum_le_sum (fun k _ => weylMin_mono_left _ _ _ hlen)) ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset_erase (0 : ℤ)
        (Finset.Icc_subset_Icc (by omega) (by omega)))
      (fun k _ _ => weylMin_nonneg _ _ (Nat.cast_nonneg _))
  · have hempty : (Finset.Icc (1 : ℤ) (N : ℤ)).filter (fun m => m + h ∈ Finset.Icc (1 : ℤ) (N : ℤ))
        = ∅ := by
      rw [fibre_eq_Icc_gen (1 : ℤ) (N : ℤ) h, Finset.Icc_eq_empty]
      exact hab
    rw [hempty, Finset.sum_empty, norm_zero, pow_two, mul_zero]
    exact add_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg (fun k _ => weylMin_nonneg _ _ (Nat.cast_nonneg _)))

/-- **Task 2 (main theorem).**  Weyl-type fourth-moment bound for the cubic sum
over `Icc 1 N`: `‖S‖⁴ ≤ (2N+1) · ∑_{|h| ≤ N} (N + ∑_{0<|k|<N} weylMin N (6hkt))`. -/
theorem norm_four_cubic_weyl_le (N : ℕ) (hN : 1 ≤ N) (t : ℝ) :
    ‖∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), E (t * ((m : ℝ) ^ 3))‖ ^ 4
      ≤ ((2 * (N : ℝ) + 1)) *
          ∑ h ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)),
            ((N : ℝ) + ∑ k ∈ (Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)).erase 0,
                weylMin (N : ℝ) (6 * (h : ℝ) * (k : ℝ) * t)) := by
  have hS : S (fun n : ℤ => n ^ 3) (Finset.Icc (1 : ℤ) (N : ℤ)) t
      = ∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), E (t * ((m : ℝ) ^ 3)) := by
    unfold S
    refine Finset.sum_congr rfl (fun m _ => congrArg E ?_)
    push_cast
    ring
  have hsub : (Finset.Icc (1 : ℤ) (N : ℤ)) - Finset.Icc (1 : ℤ) (N : ℤ)
      = Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1) := Icc_sub_Icc_eq N
  have hcard : (((Finset.Icc (1 : ℤ) (N : ℤ)) - Finset.Icc (1 : ℤ) (N : ℤ)).card : ℝ)
      ≤ 2 * (N : ℝ) + 1 := by
    rw [hsub]
    have hz : ((Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)).card : ℤ) = 2 * (N : ℤ) - 1 := by
      rw [Int.card_Icc_of_le (-(N : ℤ) + 1) ((N : ℤ) - 1)
        (by omega : (-(N : ℤ) + 1) ≤ ((N : ℤ) - 1) + 1)]
      ring
    have hz' : ((Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)).card : ℤ) ≤ 2 * (N : ℤ) + 1 := by
      rw [hz]; omega
    exact_mod_cast hz'
  have hmono : ∑ h ∈ (Finset.Icc (1 : ℤ) (N : ℤ)) - Finset.Icc (1 : ℤ) (N : ℤ),
        ‖∑ m ∈ (Finset.Icc (1 : ℤ) (N : ℤ)).filter (fun m => m + h ∈ Finset.Icc (1 : ℤ) (N : ℤ)),
            E (t * ((h : ℝ) * (3 * (m : ℝ) ^ 2 + 3 * (m : ℝ) * (h : ℝ) + (h : ℝ) ^ 2)))‖ ^ 2
      ≤ ∑ h ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ((N : ℝ) + ∑ k ∈ (Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)).erase 0,
              weylMin (N : ℝ) (6 * (h : ℝ) * (k : ℝ) * t)) := by
    rw [hsub]
    refine le_trans (Finset.sum_le_sum (fun h _ => fibre_normSq_le h t N hN)) ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc (by omega) (by omega))
      (fun x _ _ => add_nonneg (Nat.cast_nonneg _)
        (Finset.sum_nonneg (fun k _ => weylMin_nonneg _ _ (Nat.cast_nonneg _))))
  have hsumNN : 0 ≤ ∑ h ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      ((N : ℝ) + ∑ k ∈ (Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)).erase 0,
          weylMin (N : ℝ) (6 * (h : ℝ) * (k : ℝ) * t)) := by
    refine Finset.sum_nonneg (fun h _ =>
      add_nonneg (Nat.cast_nonneg _)
        (Finset.sum_nonneg (fun k _ => weylMin_nonneg _ _ (Nat.cast_nonneg _))))
  calc ‖∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ), E (t * ((m : ℝ) ^ 3))‖ ^ 4
      = ‖S (fun n : ℤ => n ^ 3) (Finset.Icc (1 : ℤ) (N : ℤ)) t‖ ^ 4 := by rw [← hS]
    _ ≤ (((Finset.Icc (1 : ℤ) (N : ℤ)) - Finset.Icc (1 : ℤ) (N : ℤ)).card : ℝ)
            * ∑ h ∈ (Finset.Icc (1 : ℤ) (N : ℤ)) - Finset.Icc (1 : ℤ) (N : ℤ),
                ‖∑ m ∈ (Finset.Icc (1 : ℤ) (N : ℤ)).filter (fun m => m + h ∈ Finset.Icc (1 : ℤ) (N : ℤ)),
                    E (t * ((h : ℝ) * (3 * (m : ℝ) ^ 2 + 3 * (m : ℝ) * (h : ℝ) + (h : ℝ) ^ 2)))‖ ^ 2 :=
          norm_four_le (Finset.Icc (1 : ℤ) (N : ℤ)) t
    _ ≤ (((Finset.Icc (1 : ℤ) (N : ℤ)) - Finset.Icc (1 : ℤ) (N : ℤ)).card : ℝ)
            * ∑ h ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
                ((N : ℝ) + ∑ k ∈ (Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)).erase 0,
                    weylMin (N : ℝ) (6 * (h : ℝ) * (k : ℝ) * t)) :=
          mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg _)
    _ ≤ (2 * (N : ℝ) + 1) * ∑ h ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ((N : ℝ) + ∑ k ∈ (Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)).erase 0,
              weylMin (N : ℝ) (6 * (h : ℝ) * (k : ℝ) * t)) :=
          mul_le_mul_of_nonneg_right hcard hsumNN

end HuaModules

