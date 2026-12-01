/-
  ModuleWeyl6.lean — cubic Weyl sums: second-moment bound with fibre-wise
  geometric-series saving.  Namespace `HuaModules`.  Pure Mathlib, no sorry.

  DEVIATIONS from the task statement (documented in agents/weyl6.md):
  1. The task's `normSq_cubic_shift_le` quantifies only `h : ℤ`, `N : ℕ`.  With
     `h : ℤ` every phase `h * (3m² + 3mh + h²)` is an integer, so `E` of it is `1`,
     the sum equals `N`, and the claimed inequality reads `N² ≤ N + (2N-2)·min(N,2)`,
     which fails at `h = 1, N = 5` (25 ≤ 21).  Repaired by adding the real
     parameter `t` (the project's standing convention `S P A t = ∑ n ∈ A, E (t * P n)`).
  2. The geometric-series denominator must be `‖E c - 1‖` (as in `geom_sum_norm_le`),
     not `‖E c‖`.
  3. At resonance `E c = 1` the fibre sum degenerates to its length `N - |k|`, so
     `min N (2 / ‖E c - 1‖) = 0` would be false; `weylMin` returns `N` there.
-/
import Mathlib

open scoped Pointwise

noncomputable section

namespace HuaModules

/-! ## 1. Algebraic identities over `ℤ` -/

theorem cubic_phase_sub (h m1 m2 : ℤ) :
    h * (3 * m1 ^ 2 + 3 * m1 * h + h ^ 2) - h * (3 * m2 ^ 2 + 3 * m2 * h + h ^ 2)
      = 3 * h * (m1 ^ 2 - m2 ^ 2) + 3 * h ^ 2 * (m1 - m2) := by
  ring

theorem quad_phase_diff (h k m : ℤ) :
    3 * h * ((m + k) ^ 2 - m ^ 2) + 3 * h ^ 2 * k = 3 * h * k * (2 * m + k + h) := by
  ring

/-! ## 2. The character `E` (restated; `ModuleWeyl5.lean` is not imported) -/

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

theorem E_zero : E 0 = 1 := by
  unfold E
  simp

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

/-! ## 3. Geometric sums over integer intervals -/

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

/-! ## 4. Double-sum regrouping (copied from `ModuleWeyl2.lean`) -/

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

/-- The fibre `{m ∈ Icc 1 N | m + k ∈ Icc 1 N}` is the interval
`Icc (max 1 (1-k)) (min N (N-k))`. -/
theorem fibre_eq_Icc (N : ℕ) (k : ℤ) :
    (Finset.Icc (1 : ℤ) (N : ℤ)).filter (fun m => m + k ∈ Finset.Icc (1 : ℤ) (N : ℤ))
      = Finset.Icc (max 1 (1 - k)) (min (N : ℤ) ((N : ℤ) - k)) := by
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by omega, by omega⟩, by omega⟩

theorem card_Icc_one_N (N : ℕ) : (Finset.Icc (1 : ℤ) (N : ℤ)).card = N := by
  have h : Finset.Icc (1 : ℤ) (N : ℤ)
      = (Finset.range N).image fun i : ℕ => (i : ℤ) + 1 := by
    ext m
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(m - 1).toNat, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  rw [h, Finset.card_image_of_injective]
  · exact Finset.card_range N
  · intro i j hij
    change ((i : ℤ) + 1 = (j : ℤ) + 1) at hij
    omega

/-! ## 5. Fibre bounds -/

/-- `min N (2 / ‖E c - 1‖)`, except at the resonance `E c = 1` where the geometric
sum degenerates and the trivial length bound `N` is the correct one. -/
def weylMin (N c : ℝ) : ℝ := if E c = 1 then N else min N (2 / ‖E c - 1‖)

theorem weylMin_le (N c : ℝ) : weylMin N c ≤ N := by
  unfold weylMin
  split
  · exact le_refl _
  · exact min_le_left _ _

/-- Trivial bound: every fibre sum has norm at most `N`. -/
theorem fibre_sum_le_card (c : ℝ) (N : ℕ) (k : ℤ) :
    ‖∑ m ∈ (Finset.Icc (1 : ℤ) (N : ℤ)).filter (fun m => m + k ∈ Finset.Icc (1 : ℤ) (N : ℤ)),
        E (c * (m : ℝ))‖ ≤ (N : ℝ) := by
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans (Finset.sum_le_sum (fun m _ => (E_norm _).le)) ?_
  have hsum : ∑ m ∈ (Finset.Icc (1 : ℤ) (N : ℤ)).filter (fun m => m + k ∈ Finset.Icc (1 : ℤ) (N : ℤ)),
      (1 : ℝ)
      = ((Finset.Icc (1 : ℤ) (N : ℤ)).filter (fun m => m + k ∈ Finset.Icc (1 : ℤ) (N : ℤ))).card := by
    simp [Finset.sum_const]
  have hle := Finset.card_filter_le (Finset.Icc (1 : ℤ) (N : ℤ))
    (fun m => m + k ∈ Finset.Icc (1 : ℤ) (N : ℤ))
  rw [card_Icc_one_N] at hle
  rw [hsum]
  exact mod_cast hle

/-- Fibre bound: `‖∑_{m ∈ fibre k} e(6hkt·m)‖ ≤ weylMin N (6hkt)`. -/
theorem fibre_sum_norm_le (h : ℤ) (t : ℝ) (N : ℕ) (k : ℤ) :
    ‖∑ m ∈ (Finset.Icc (1 : ℤ) (N : ℤ)).filter (fun m => m + k ∈ Finset.Icc (1 : ℤ) (N : ℤ)),
        E (6 * (h : ℝ) * (k : ℝ) * t * (m : ℝ))‖
      ≤ weylMin (N : ℝ) (6 * (h : ℝ) * (k : ℝ) * t) := by
  unfold weylMin
  split
  · exact fibre_sum_le_card _ N k
  · refine le_min (fibre_sum_le_card _ N k) ?_
    rw [fibre_eq_Icc]
    refine geom_sum_Icc_norm_le _ _ _ ?_
    assumption

/-! ## 6. The phase computation over `ℝ` -/

theorem phi_shift (h : ℤ) (t : ℝ) (k m : ℤ) :
    t * ((h : ℝ) * (3 * ((m + k : ℤ) : ℝ) ^ 2 + 3 * ((m + k : ℤ) : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))
      - t * ((h : ℝ) * (3 * (m : ℝ) ^ 2 + 3 * (m : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))
    = 6 * (h : ℝ) * (k : ℝ) * t * (m : ℝ)
        + 3 * (h : ℝ) * (k : ℝ) * t * ((k : ℝ) + (h : ℝ)) := by
  push_cast
  ring

/-! ## 7. Main theorem -/

/-- Per-difference bound: the norm of the `k`-fibre sum of phase differences is at most
`weylMin N (6hkt)`. -/
theorem fibre_sum_phase_le (h : ℤ) (t : ℝ) (N : ℕ) (k : ℤ) :
    ‖∑ m ∈ (Finset.Icc (1 : ℤ) (N : ℤ)).filter (fun m => m + k ∈ Finset.Icc (1 : ℤ) (N : ℤ)),
        E (t * ((h : ℝ) * (3 * (((m : ℤ) + k : ℤ) : ℝ) ^ 2
            + 3 * (((m : ℤ) + k : ℤ) : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))
          - t * ((h : ℝ) * (3 * (m : ℝ) ^ 2 + 3 * (m : ℝ) * (h : ℝ) + (h : ℝ) ^ 2)))‖
      ≤ weylMin (N : ℝ) (6 * (h : ℝ) * (k : ℝ) * t) := by
  refine le_trans ?_ (fibre_sum_norm_le h t N k)
  have hsum : ∑ m ∈ (Finset.Icc (1 : ℤ) (N : ℤ)).filter (fun m => m + k ∈ Finset.Icc (1 : ℤ) (N : ℤ)),
        E (t * ((h : ℝ) * (3 * (((m : ℤ) + k : ℤ) : ℝ) ^ 2
            + 3 * (((m : ℤ) + k : ℤ) : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))
          - t * ((h : ℝ) * (3 * (m : ℝ) ^ 2 + 3 * (m : ℝ) * (h : ℝ) + (h : ℝ) ^ 2)))
      = ∑ m ∈ (Finset.Icc (1 : ℤ) (N : ℤ)).filter (fun m => m + k ∈ Finset.Icc (1 : ℤ) (N : ℤ)),
          E (6 * (h : ℝ) * (k : ℝ) * t * (m : ℝ)
            + 3 * (h : ℝ) * (k : ℝ) * t * ((k : ℝ) + (h : ℝ))) :=
    Finset.sum_congr rfl (fun m _ => by rw [phi_shift h t k m])
  have hfac : ∑ m ∈ (Finset.Icc (1 : ℤ) (N : ℤ)).filter (fun m => m + k ∈ Finset.Icc (1 : ℤ) (N : ℤ)),
        E (6 * (h : ℝ) * (k : ℝ) * t * (m : ℝ)
          + 3 * (h : ℝ) * (k : ℝ) * t * ((k : ℝ) + (h : ℝ)))
      = E (3 * (h : ℝ) * (k : ℝ) * t * ((k : ℝ) + (h : ℝ)))
          * ∑ m ∈ (Finset.Icc (1 : ℤ) (N : ℤ)).filter (fun m => m + k ∈ Finset.Icc (1 : ℤ) (N : ℤ)),
              E (6 * (h : ℝ) * (k : ℝ) * t * (m : ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun m _ => (E_add _ _).trans (mul_comm _ _))
  rw [hsum, hfac, norm_mul, E_norm, one_mul]

theorem normSq_cubic_shift_le (h : ℤ) (t : ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ‖∑ m ∈ Finset.Icc (1 : ℤ) (N : ℤ),
        E (t * ((h : ℝ) * (3 * (m : ℝ) ^ 2 + 3 * (m : ℝ) * (h : ℝ) + (h : ℝ) ^ 2)))‖ ^ 2
      ≤ (N : ℝ) +
          ∑ k ∈ (Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)).erase 0,
            weylMin (N : ℝ) (6 * (h : ℝ) * (k : ℝ) * t) := by
  set A : Finset ℤ := Finset.Icc (1 : ℤ) (N : ℤ) with hA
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
  have h5 : A - A = Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1) := by
    rw [hA]
    exact Icc_sub_Icc_eq N
  have hD : ∑ m1 ∈ A, ∑ m2 ∈ A,
        E (t * ((h : ℝ) * (3 * (m1 : ℝ) ^ 2 + 3 * (m1 : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))
          - t * ((h : ℝ) * (3 * (m2 : ℝ) ^ 2 + 3 * (m2 : ℝ) * (h : ℝ) + (h : ℝ) ^ 2)))
      = ∑ k ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1),
          ∑ m ∈ A.filter (fun m => m + k ∈ A),
            E (t * ((h : ℝ) * (3 * ((m + k : ℤ) : ℝ) ^ 2
                + 3 * ((m + k : ℤ) : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))
              - t * ((h : ℝ) * (3 * (m : ℝ) ^ 2 + 3 * (m : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))) := by
    rw [h3, h4, h5]
  show ‖S‖ ^ 2 ≤
    (N : ℝ) + ∑ k ∈ (Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1)).erase 0,
      weylMin (N : ℝ) (6 * (h : ℝ) * (k : ℝ) * t)
  rw [h2, h1, hD]
  refine le_trans (norm_sum_le _ _) ?_
  refine le_trans (Finset.sum_le_sum (fun k _ => fibre_sum_phase_le h t N k)) ?_
  · have h0 : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ) + 1) ((N : ℤ) - 1) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.sum_erase_add _ _ h0, add_comm]
    exact add_le_add (weylMin_le _ _) (le_refl _)

end HuaModules
