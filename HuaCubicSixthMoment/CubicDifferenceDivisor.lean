/-
# Counting solutions of `u³ − v³ = D`

Line A, level 8 (Hua mean value → 6th moment of cubic Weyl sums), counting step.

## Mathematical content

For `D ≠ 0`, `u³ − v³ = (u − v)(u² + uv + v²)`, so `u − v ∣ D` and `u ≠ v`.
Given `d := u − v`, the pair `(u, v)` is determined by `d` together with
`E := u² + uv + v² = D / d`: substituting `u = v + d` gives
`3v² + 3vd + d² = E`, and if `(v, v')` are two solutions of this quadratic
then `3(v − v')(v + v' + d) = 0`, so on the nonnegative quadrant the second
factor equals `u + v' ≥ 0`, and equality `u + v' = 0` forces `u = v' = 0`,
whence `d = −v` and `u' = d' = d = −v ≤ 0` so `u' = 0`, `v = 0`, i.e. `D = 0`,
a contradiction.  Hence `(u, v) ↦ |u − v|` is injective on nonnegative-quadrant
solutions and lands in the positive divisors of `|D|`:

  `#{(u,v) ∈ [1,N]² : u³ − v³ = D} ≤ τ(|D|)`.

## Why the full box `[-N,N]²` needs a factor 2

The involution `(u, v) ↦ (−v, −u)` preserves `u³ − v³` and `u − v`, so solutions
come in pairs sharing the same divisor `d`.  For `D = 1` the box already contains
the two distinct solutions `(1, 0)` and `(0, −1)` while `τ(1) = 1`, so the bound
`τ(|D|)` is FALSE for the full box (counterexample `D = ±1`).  The full box holds
with `2 · τ(|D|)`: the involution pair is separated by the sign of `u + v`
(`(u,v) ↦ (|u−v|, if u+v < 0 then 1 else 0)` is injective).
Brute force over `|D| ≤ 5000` confirms both statements and shows no violation of
the `τ` bound on the box once `|D| ≥ 2` (that sharper form needs a subtler
injection and is not proved here).
-/
import Mathlib

open scoped BigOperators
open Finset Int

namespace HuaCubicDiv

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
  have h3 : 3 * ((v - v') * (v + v' + d)) = 0 := by linear_combination h_eq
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

/-- **Goal 2 (corrected domain).**  Explicit injection of the nonnegative-quadrant
solutions of `u³ − v³ = D` into the divisors of `|D|`, `(u, v) ↦ |u − v|`.
(The unrestricted domain `{p : ℤ × ℤ // p.1³ − p.2³ = D}` of the task sheet is
impossible: for `D = 1` it has two elements `(1,0) ≠ (0,−1)` but `τ(1) = 1`.) -/
noncomputable def cubicDiffToDivisor (D : ℤ) (hD : D ≠ 0) :
    {p : ℤ × ℤ // 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ^ 3 - p.2 ^ 3 = D} →
      {d : ℕ // d ∣ D.natAbs} :=
  fun p => ⟨(p.1.1 - p.1.2).natAbs, Int.natAbs_dvd_natAbs.mpr
    ⟨p.1.2 ^ 2 + p.1.1 * p.1.2 + p.1.1 ^ 2,
      calc D = p.1.1 ^ 3 - p.1.2 ^ 3 := p.2.2.2.symm
        _ = (p.1.1 - p.1.2) * (p.1.1 ^ 2 + p.1.1 * p.1.2 + p.1.2 ^ 2) :=
          cubic_diff_factor _ _
        _ = (p.1.1 - p.1.2) * (p.1.2 ^ 2 + p.1.1 * p.1.2 + p.1.1 ^ 2) := by ring⟩⟩

theorem cubicDiffToDivisor_injective (D : ℤ) (hD : D ≠ 0) :
    Function.Injective (cubicDiffToDivisor D hD) := by
  intro p q heq
  have hnu : (p.1.1 - p.1.2).natAbs = (q.1.1 - q.1.2).natAbs := congrArg Subtype.val heq
  obtain ⟨h1, h2⟩ :=
    cubic_inj D hD p.2.1 p.2.2.1 q.2.1 q.2.2.1 p.2.2.2 q.2.2.2 hnu
  exact Subtype.ext (Prod.ext h1 h2)

/-- **Main theorem (Goal 1, corrected to the nonnegative box `[1,N]²`, which is
also the requested Goal 3 form).**  The number of integer pairs `1 ≤ u, v ≤ N`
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
      (card_image_of_injOn hinj).symm
    _ ≤ (Nat.divisors D.natAbs).card := card_le_card hsub

/-- **Full box `[-N,N]²` (original Goal 1 semantics) with the factor 2 that the
involution `(u,v) ↦ (−v,−u)` forces; `D = ±1` shows `τ(|D|)` alone is false.** -/
theorem cubic_diff_solutions_box_le_two_mul_divisors (D : ℤ) (hD : D ≠ 0) (N : ℕ) :
    ((Icc (-(N : ℤ)) (N : ℤ) ×ˢ Icc (-(N : ℤ)) (N : ℤ)).filter
        (fun p : ℤ × ℤ => p.1 ^ 3 - p.2 ^ 3 = D)).card ≤
      2 * (Nat.divisors D.natAbs).card := by
  set s := (Icc (-(N : ℤ)) (N : ℤ) ×ˢ Icc (-(N : ℤ)) (N : ℤ)).filter
      (fun p : ℤ × ℤ => p.1 ^ 3 - p.2 ^ 3 = D) with hs
  set f : ℤ × ℤ → ℕ × ℕ :=
    fun p => ((p.1 - p.2).natAbs, if p.1 + p.2 < 0 then 1 else 0) with hf
  have hsub : s.image f ⊆ Nat.divisors D.natAbs ×ˢ ({0, 1} : Finset ℕ) := by
    intro x hx
    rw [mem_image] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    rw [mem_filter] at hp
    obtain ⟨_, hpeq⟩ := hp
    rw [mem_product, Nat.mem_divisors]
    refine ⟨⟨Int.natAbs_dvd_natAbs.mpr ⟨p.2 ^ 2 + p.1 * p.2 + p.1 ^ 2, ?_⟩,
      Int.natAbs_ne_zero.mpr hD⟩, ?_⟩
    · rw [← hpeq]
      ring
    · show (if p.1 + p.2 < 0 then (1 : ℕ) else 0) ∈ ({0, 1} : Finset ℕ)
      by_cases hlt : p.1 + p.2 < 0 <;> simp [hlt]
  have hinj : Set.InjOn f (↑s) := by
    intro p hp q hq heq
    rw [Finset.mem_coe, mem_filter] at hp hq
    obtain ⟨_, hpeq⟩ := hp
    obtain ⟨_, hpeq'⟩ := hq
    have hfst : (p.1 - p.2).natAbs = (q.1 - q.2).natAbs := by
      simpa [f] using congrArg Prod.fst heq
    have hsnd : (if p.1 + p.2 < 0 then (1 : ℕ) else 0) =
        if q.1 + q.2 < 0 then 1 else 0 := by simpa [f] using congrArg Prod.snd heq
    have hsign : q.1 - q.2 = p.1 - p.2 ∨ q.1 - q.2 = -(p.1 - p.2) := by omega
    rcases hsign with hdd | hdd
    · rcases cubic_same_d D hD hdd.symm hpeq hpeq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · -- partner: distinguish by the sign of `u + v`
        have hsum : q.1 + q.2 = -(p.1 + p.2) := by rw [h1, h2]; ring
        rw [hsum] at hsnd
        rcases lt_trichotomy (p.1 + p.2) 0 with hlt | he0 | hgt
        · rw [if_pos hlt, if_neg (by linarith : ¬(-(p.1 + p.2) < 0))] at hsnd
          omega
        · exact Prod.ext (by linarith [h1, h2]) (by linarith [h1, h2])
        · rw [if_neg (by linarith : ¬(p.1 + p.2 < 0)), if_pos (by linarith : -(p.1 + p.2) < 0)]
            at hsnd
          omega
    · exfalso
      exact cubic_neg_d D hD hpeq hpeq' hdd
  have hcard2 : ({0, 1} : Finset ℕ).card = 2 := by decide
  calc s.card = (s.image f).card := (card_image_of_injOn hinj).symm
    _ ≤ (Nat.divisors D.natAbs ×ˢ ({0, 1} : Finset ℕ)).card := card_le_card hsub
    _ = (Nat.divisors D.natAbs).card * 2 := by rw [card_product, hcard2]
    _ ≤ 2 * (Nat.divisors D.natAbs).card := by rw [Nat.mul_comm]

end HuaCubicDiv

