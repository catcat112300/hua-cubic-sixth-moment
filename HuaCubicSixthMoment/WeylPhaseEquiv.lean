import Mathlib

/-!
# ModuleWeyl3：三次 Weyl 差分的相位碰撞代数

`F h m = h * (3m² + 3mh + h²)` 是三次差分的相位多项式（h 为两点之差）。
本文件证明固定 `h ≠ 0` 时 `F h m = F h m'` 当且仅当 `m = m'` 或 `m + m' = -h`，
并把该事实转移到有限集合上「相位相等点对」的计数。
-/

/-- 三次 Weyl 相位多项式。 -/
def F (h m : ℤ) : ℤ := h * (3 * m ^ 2 + 3 * m * h + h ^ 2)

theorem cubic_shift_eq_iff (h : ℤ) (hh : h ≠ 0) (m m' : ℤ) :
    h * (3 * m ^ 2 + 3 * m * h + h ^ 2) = h * (3 * m' ^ 2 + 3 * m' * h + h ^ 2) ↔
      (m = m' ∨ m + m' = -h) := by
  constructor
  · intro hEq
    have h1 : 3 * m ^ 2 + 3 * m * h + h ^ 2 = 3 * m' ^ 2 + 3 * m' * h + h ^ 2 :=
      Int.eq_of_mul_eq_mul_left hh hEq
    have key : (m - m') * (3 * (m + m') + 3 * h) = 0 := by
      have h2 : (m - m') * (3 * (m + m') + 3 * h)
          = (3 * m ^ 2 + 3 * m * h + h ^ 2) - (3 * m' ^ 2 + 3 * m' * h + h ^ 2) := by ring
      rw [h2, h1]
      ring
    cases mul_eq_zero.mp key with
    | inl hm => exact Or.inl (by omega)
    | inr hm => exact Or.inr (by omega)
  · rintro (rfl | hsum)
    · ring
    · have h2 : m' = -h - m := by omega
      subst h2
      ring

/-- 非对角的相位相等点对集合 **等于** 非对角的十字准线集合（逐点外延）。 -/
theorem filter_phase_eq_set (h : ℤ) (hh : h ≠ 0) (s : Finset ℤ) :
    (s ×ˢ s).filter (fun p => p.1 ≠ p.2 ∧ F h p.1 = F h p.2)
      = (s ×ˢ s).filter (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 = -h) := by
  apply Finset.ext
  intro p
  rw [Finset.mem_filter, Finset.mem_filter]
  constructor
  · rintro ⟨hp, hne, hF⟩
    refine ⟨hp, hne, ?_⟩
    cases (cubic_shift_eq_iff h hh p.1 p.2).mp hF with
    | inl e => exact absurd e hne
    | inr e => exact e
  · rintro ⟨hp, hne, hsum⟩
    exact ⟨hp, hne, (cubic_shift_eq_iff h hh p.1 p.2).mpr (Or.inr hsum)⟩

/-- 计数定理（修正版：右端保留 `p.1 ≠ p.2`；原任务式右端缺该条件时为假，见下方反例）。 -/
theorem card_eq_phase_iff_crosshair (h : ℤ) (hh : h ≠ 0) (s : Finset ℤ) :
    ((s ×ˢ s).filter (fun p => p.1 ≠ p.2 ∧ F h p.1 = F h p.2)).card
      = ((s ×ˢ s).filter (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 = -h)).card :=
  congr_arg Finset.card (filter_phase_eq_set h hh s)

/-- 若 `s` 不含 `2m = -h` 的半程点，右端可去掉 `p.1 ≠ p.2`（最接近原任务声明的可用形式）。 -/
theorem card_eq_phase_iff_crosshair_of_no_half (h : ℤ) (hh : h ≠ 0) (s : Finset ℤ)
    (hd : ∀ m ∈ s, 2 * m ≠ -h) :
    ((s ×ˢ s).filter (fun p => p.1 ≠ p.2 ∧ F h p.1 = F h p.2)).card
      = ((s ×ˢ s).filter (fun p => p.1 + p.2 = -h)).card := by
  have h2 : (s ×ˢ s).filter (fun p => p.1 + p.2 = -h)
      = (s ×ˢ s).filter (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 = -h) := by
    apply Finset.ext
    intro p
    rw [Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨hp, hsum⟩
      refine ⟨hp, ?_, hsum⟩
      intro heq
      have hm : p.1 ∈ s := (Finset.mem_product.mp hp).1
      have h2m : 2 * p.1 = -h := by omega
      exact hd p.1 hm h2m
    · rintro ⟨hp, _, hsum⟩
      exact ⟨hp, hsum⟩
  rw [h2]
  exact card_eq_phase_iff_crosshair h hh s

/-- 原任务式（右端无 `p.1 ≠ p.2`）为假：`h = 2, s = {-1}` 时左端 0、右端 1。 -/
example :
    let S : Finset ℤ := {-1}
    ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ F 2 p.1 = F 2 p.2)).card = 0 ∧
      ((S ×ˢ S).filter (fun p => p.1 + p.2 = -2)).card = 1 := by
  decide

example : (3 * (5 : ℤ) ^ 2 + 3 * 5 * 2 + 2 ^ 2) = (3 * (-7 : ℤ) ^ 2 + 3 * (-7) * 2 + 2 ^ 2) := by
  norm_num

-- 手算自检：s = {-4,-3,-1,2}, h = 2。
-- 相位相等非对角点对：(-4,2),(2,-4)（F 2 (-4) = F 2 2 = 56）；
-- 十字准线 m + m' = -2 非对角点对：同为这两个。两个 #eval 都应输出 2。
#eval
  let S : Finset ℤ := {-4, -3, -1, 2}
  ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ F 2 p.1 = F 2 p.2)).card

#eval
  let S : Finset ℤ := {-4, -3, -1, 2}
  ((S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ p.1 + p.2 = -2)).card

