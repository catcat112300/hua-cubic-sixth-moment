import Mathlib

open Finset Nat Real

/-!
# The divisor function is sub-polynomial

For every `η > 0` there is a constant `C > 0` such that `#(Nat.divisors n) ≤ C * n ^ η`
for all `n ≥ 1`. Hard dependency of Line A level 8 (Hua's eighth-moment).
-/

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
        nlinarith
      have h3 : (1 : ℝ) / (A : ℝ) ≤ η / 2 := by
        have h4 : (2 : ℝ) ≤ (A : ℝ) * η := by
          have := hA
          rw [div_le_iff₀ hη] at this
          linarith
        field_simp [hApos.ne']
        nlinarith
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

