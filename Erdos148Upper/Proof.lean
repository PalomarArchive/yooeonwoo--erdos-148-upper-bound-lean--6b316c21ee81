module

public import Erdos148Upper.Defs
public import Mathlib

@[expose] public section

/-!
# Upper Bound for Erdős Problem 148

A self-contained proof of `Erdos148.erdos_148.variants.upper_bound`:
there exists `o = o(1)` such that eventually `(F k : ℝ) ≤ c₀ ^ ((1 / 5 + o k) * 2 ^ k)`.

We actually prove the slightly stronger bound `(F k : ℝ) ≤ c₀ ^ ((1 / 5) * 2 ^ k)` for all
sufficiently large `k` (taking `o = 0`), via:
1. Curtiss's theorem (`1 - ∑_{i < r} 1/x_i ≥ 1 / u_r`) via Abel summation and AM-GM.
2. Elementary divisor bound `τ(N) ≤ C_δ N^δ`.
3. A 3-term Egyptian fraction bound `f_3(m, n) ≪_δ (n / m)^(2/3) n^(13 δ)`.
4. A 4-term Egyptian fraction bound `f_4(m, n) ≪ n^(11/6)` by summing `f_3`.
5. Splitting `k`-term unit fraction sums into a prefix of length `k - 4` and a 4-term suffix,
   giving exponent `(1 + 11/6) / 16 = 17/96 < 1/5`.
-/

open Filter Real Finset

namespace Erdos148Upper

/- Section 1: Sylvester sequence `Erdos148.u` and constant `Erdos148.c₀` -/

lemma u_pos (n : ℕ) : 0 < Erdos148.u n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [Erdos148.u]
    exact Nat.mul_pos ih (Nat.succ_pos _)

lemma u_add_one_le_two_pow (n : ℕ) : Erdos148.u n + 1 ≤ 2 ^ (2 ^ n) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [Erdos148.u]
    have h1 : Erdos148.u n * (Erdos148.u n + 1) + 1 ≤ (Erdos148.u n + 1) * (Erdos148.u n + 1) := by
      nlinarith
    have h2 : (Erdos148.u n + 1) * (Erdos148.u n + 1) ≤ 2 ^ (2 ^ n) * 2 ^ (2 ^ n) :=
      Nat.mul_le_mul ih ih
    have h3 : 2 ^ (2 ^ n) * 2 ^ (2 ^ n) = 2 ^ (2 ^ (n + 1)) := by
      rw [← pow_add, pow_succ, mul_two]
    omega

lemma c0_bddAbove : BddAbove (Set.range fun n : ℕ => (Erdos148.u n : ℝ) ^ ((1 : ℝ) / 2 ^ n)) := by
  refine ⟨2, ?_⟩
  rintro _ ⟨n, rfl⟩
  have h1 : (Erdos148.u n : ℝ) ≤ (2 : ℝ) ^ (2 ^ n : ℕ) := by
    have := u_add_one_le_two_pow n
    exact_mod_cast (by omega : Erdos148.u n ≤ 2 ^ (2 ^ n))
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  calc (Erdos148.u n : ℝ) ^ ((1 : ℝ) / 2 ^ n)
      ≤ ((2 : ℝ) ^ (2 ^ n : ℕ)) ^ ((1 : ℝ) / 2 ^ n) := by
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by positivity)
    _ = (2 : ℝ) ^ (((2 ^ n : ℕ) : ℝ) * ((1 : ℝ) / 2 ^ n)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    _ = 2 := by
        push_cast
        rw [mul_one_div_cancel hpos.ne', Real.rpow_one]

lemma u_le_c0_pow (n : ℕ) : (Erdos148.u n : ℝ) ≤ Erdos148.c₀ ^ (2 ^ n : ℕ) := by
  have hle : (Erdos148.u n : ℝ) ^ ((1 : ℝ) / 2 ^ n) ≤ Erdos148.c₀ :=
    le_ciSup c0_bddAbove n
  have hnn : 0 ≤ (Erdos148.u n : ℝ) ^ ((1 : ℝ) / 2 ^ n) := by positivity
  have hpow := pow_le_pow_left₀ hnn hle (2 ^ n)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have heq : ((Erdos148.u n : ℝ) ^ ((1 : ℝ) / 2 ^ n)) ^ (2 ^ n) = (Erdos148.u n : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    push_cast
    rw [one_div_mul_cancel hpos.ne', Real.rpow_one]
  linarith

lemma one_lt_c0 : (1 : ℝ) < Erdos148.c₀ := by
  have hle : (Erdos148.u 1 : ℝ) ^ ((1 : ℝ) / 2 ^ 1) ≤ Erdos148.c₀ :=
    le_ciSup c0_bddAbove 1
  have hu1 : Erdos148.u 1 = 2 := rfl
  rw [hu1] at hle
  have h1 : (1 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 2 ^ 1) :=
    Real.one_lt_rpow (by norm_num) (by norm_num)
  linarith

lemma prod_u_le (r : ℕ) : ∏ i ∈ Finset.range r, Erdos148.u i ≤ Erdos148.u r := by
  induction r with
  | zero => simp [Erdos148.u]
  | succ r ih =>
    rw [Finset.prod_range_succ]
    simp only [Erdos148.u]
    calc (∏ i ∈ Finset.range r, Erdos148.u i) * Erdos148.u r
        ≤ Erdos148.u r * Erdos148.u r := Nat.mul_le_mul_right _ ih
      _ ≤ Erdos148.u r * (Erdos148.u r + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)

lemma sylvester_sum (r : ℕ) :
    ∑ i ∈ Finset.range r, (1 : ℚ) / (Erdos148.u i + 1) = 1 - 1 / (Erdos148.u r : ℚ) := by
  induction r with
  | zero => simp [Erdos148.u]
  | succ r ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Erdos148.u, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hu : (Erdos148.u r : ℚ) ≠ 0 := by exact_mod_cast (u_pos r).ne'
    have hu1 : (Erdos148.u r : ℚ) + 1 ≠ 0 := by positivity
    field_simp
    ring

lemma sylvester_prod (r : ℕ) :
    ∏ i ∈ Finset.range r, (Erdos148.u i + 1) = Erdos148.u r := by
  induction r with
  | zero => simp [Erdos148.u]
  | succ r ih =>
    rw [Finset.prod_range_succ, ih]
    rfl

/- Section 2: Curtiss's theorem via Abel summation and AM-GM -/

lemma abel_summation (r : ℕ) (hr : 1 ≤ r) (x d : ℕ → ℝ) :
    ∑ i ∈ Finset.range r, x i * d i =
      x (r - 1) * (∑ j ∈ Finset.range r, d j) -
        ∑ i ∈ Finset.range (r - 1), (x (i + 1) - x i) * (∑ j ∈ Finset.range (i + 1), d j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  clear hr
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [Finset.sum_range_succ (fun i => x i * d i), ih]
    rw [Finset.sum_range_succ (fun i => (x (i + 1) - x i) * (∑ j ∈ Finset.range (i + 1), d j))]
    rw [Finset.sum_range_succ d (m + 1)]
    ring

lemma prod_le_pow_mean {r : ℕ} (hr : 1 ≤ r) (y : ℕ → ℝ) (hy : ∀ i < r, 0 < y i) :
    ∏ i ∈ Finset.range r, y i ≤ ((∑ i ∈ Finset.range r, y i) / r) ^ r := by
  set S : ℝ := ∑ i ∈ Finset.range r, y i
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
  have hS_pos : 0 < S := by
    apply Finset.sum_pos
    · intro i hi; exact hy i (Finset.mem_range.mp hi)
    · exact ⟨0, Finset.mem_range.mpr hr⟩
  set A : ℝ := S / r
  have hA_pos : 0 < A := div_pos hS_pos hr_pos
  have hprod : ∏ i ∈ Finset.range r, (y i / A) ≤ ∏ i ∈ Finset.range r, Real.exp (y i / A - 1) := by
    apply Finset.prod_le_prod₀
    · intro i hi; exact div_nonneg (hy i (Finset.mem_range.mp hi)).le hA_pos.le
    · intro i _; linarith [Real.add_one_le_exp (y i / A - 1)]
  rw [← Real.exp_sum] at hprod
  have hsum_zero : ∑ i ∈ Finset.range r, (y i / A - 1) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
    change S / (S / r) - r = 0
    field_simp [hS_pos.ne', hr_pos.ne']
    ring
  rw [hsum_zero, Real.exp_zero] at hprod
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range] at hprod
  rwa [div_le_one (pow_pos hA_pos r)] at hprod

lemma rat_one_sub_sum_ge_inv_prod (r : ℕ) (x : ℕ → ℕ)
    (hpos : ∀ i < r, 0 < x i)
    (hlt : ∑ i ∈ Finset.range r, (1 : ℚ) / x i < 1) :
    (1 : ℚ) / (∏ i ∈ Finset.range r, x i : ℕ) ≤ 1 - ∑ i ∈ Finset.range r, (1 : ℚ) / x i := by
  set P : ℕ := ∏ i ∈ Finset.range r, x i
  have hP_pos : 0 < P := Finset.prod_pos fun i hi => hpos i (Finset.mem_range.mp hi)
  have hP_q : (0 : ℚ) < P := by exact_mod_cast hP_pos
  set Q : ℕ := ∑ i ∈ Finset.range r, ∏ j ∈ (Finset.range r).erase i, x j
  have hmul : (P : ℚ) * (∑ i ∈ Finset.range r, (1 : ℚ) / x i) = (Q : ℚ) := by
    rw [Finset.mul_sum]
    push_cast [P, Q]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hxi : (x i : ℚ) ≠ 0 := by exact_mod_cast (hpos i (Finset.mem_range.mp hi)).ne'
    rw [← Finset.mul_prod_erase (Finset.range r) (fun j => (x j : ℚ)) hi]
    field_simp [hxi]
  have hQP_lt : Q < P := by
    have h1 : (Q : ℚ) < (P : ℚ) := by
      rw [← hmul]
      nlinarith
    exact_mod_cast h1
  have hdiff : (1 : ℚ) ≤ (P : ℚ) - (Q : ℚ) := by
    exact_mod_cast (by omega : (1 : ℤ) ≤ (P : ℤ) - (Q : ℤ))
  rw [div_le_iff₀ hP_q]
  linarith

lemma curtiss_theorem : ∀ (r : ℕ) (x : ℕ → ℕ),
    (∀ i < r, 0 < x i) →
    (∀ i j, i ≤ j → j < r → x i ≤ x j) →
    ∑ i ∈ Finset.range r, (1 : ℚ) / x i < 1 →
    (1 : ℚ) / Erdos148.u r ≤ 1 - ∑ i ∈ Finset.range r, (1 : ℚ) / x i := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro x hpos hmono hlt
    rcases eq_or_ne r 0 with rfl | hr0
    · simp [Erdos148.u]
    have hr1 : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
    by_contra hcontra
    push Not at hcontra
    set d : ℕ → ℝ := fun i => (1 : ℝ) / ((Erdos148.u i + 1 : ℕ) : ℝ) - (1 : ℝ) / (x i : ℝ)
    set S : ℕ → ℝ := fun k => ∑ j ∈ Finset.range k, d j
    have hS_eq : ∀ k, S k = 1 - (1 : ℝ) / (Erdos148.u k : ℝ) - ∑ j ∈ Finset.range k, (1 : ℝ) / (x j : ℝ) := by
      intro k
      simp only [S, d, Finset.sum_sub_distrib]
      have hsyl := sylvester_sum k
      have hsylR : ∑ j ∈ Finset.range k, (1 : ℝ) / ((Erdos148.u j + 1 : ℕ) : ℝ) =
          1 - 1 / (Erdos148.u k : ℝ) := by
        have := congr_arg ((↑) : ℚ → ℝ) hsyl
        push_cast at this ⊢
        exact this
      linarith
    have hS_nonneg : ∀ k < r, 0 ≤ S k := by
      intro k hk
      have hlt_k : ∑ j ∈ Finset.range k, (1 : ℚ) / x j < 1 := by
        have hsub : ∑ j ∈ Finset.range k, (1 : ℚ) / x j ≤ ∑ j ∈ Finset.range r, (1 : ℚ) / x j := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk.le)
          intro i _ _; positivity
        linarith
      have hih := ih k hk x (fun i hi => hpos i (lt_trans hi hk))
        (fun i j hij hj => hmono i j hij (lt_trans hj hk)) hlt_k
      have hihR : (1 : ℝ) / (Erdos148.u k : ℝ) ≤ 1 - ∑ j ∈ Finset.range k, (1 : ℝ) / (x j : ℝ) := by
        have := (Rat.cast_le (K := ℝ)).mpr hih
        push_cast at this
        exact this
      rw [hS_eq k]
      linarith
    have hSr_neg : S r < 0 := by
      have hcontraR : 1 - ∑ j ∈ Finset.range r, (1 : ℝ) / (x j : ℝ) < (1 : ℝ) / (Erdos148.u r : ℝ) := by
        have := (Rat.cast_lt (K := ℝ)).mpr hcontra
        push_cast at this
        exact this
      rw [hS_eq r]
      linarith
    have habel := abel_summation r hr1 (fun i => (x i : ℝ)) d
    have hterm_nonneg : 0 ≤ ∑ i ∈ Finset.range (r - 1),
        ((x (i + 1) : ℝ) - (x i : ℝ)) * S (i + 1) := by
      apply Finset.sum_nonneg
      intro i hi
      have hi' : i + 1 < r := by
        have := Finset.mem_range.mp hi
        omega
      apply mul_nonneg
      · have := hmono i (i + 1) (Nat.le_succ i) hi'
        have : (x i : ℝ) ≤ (x (i + 1) : ℝ) := by exact_mod_cast this
        linarith
      · exact hS_nonneg (i + 1) hi'
    have hxr_pos : (0 : ℝ) < (x (r - 1) : ℝ) := by
      exact_mod_cast hpos (r - 1) (by omega)
    have hsum_neg : ∑ i ∈ Finset.range r, (x i : ℝ) * d i < 0 := by
      have h1 : (x (r - 1) : ℝ) * S r < 0 := mul_neg_of_pos_of_neg hxr_pos hSr_neg
      change ∑ i ∈ Finset.range r, (x i : ℝ) * d i =
        (x (r - 1) : ℝ) * S r - ∑ i ∈ Finset.range (r - 1), ((x (i + 1) : ℝ) - (x i : ℝ)) * S (i + 1) at habel
      linarith
    have hsum_rewrite : ∑ i ∈ Finset.range r, (x i : ℝ) * d i =
        (∑ i ∈ Finset.range r, (x i : ℝ) / ((Erdos148.u i + 1 : ℕ) : ℝ)) - r := by
      have h1 : ∀ i ∈ Finset.range r,
          (x i : ℝ) * d i = (x i : ℝ) / ((Erdos148.u i + 1 : ℕ) : ℝ) - 1 := by
        intro i hi
        have hxi : (x i : ℝ) ≠ 0 := by exact_mod_cast (hpos i (Finset.mem_range.mp hi)).ne'
        simp only [d, mul_sub, mul_one_div, div_self hxi]
      rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one]
    rw [hsum_rewrite] at hsum_neg
    have hmean_lt : (∑ i ∈ Finset.range r, (x i : ℝ) / ((Erdos148.u i + 1 : ℕ) : ℝ)) / r < 1 := by
      have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr1
      rw [div_lt_one hr_pos]
      linarith
    have hy_pos : ∀ i < r, (0 : ℝ) < (x i : ℝ) / ((Erdos148.u i + 1 : ℕ) : ℝ) := by
      intro i hi
      apply div_pos
      · exact_mod_cast hpos i hi
      · positivity
    have hamgm := prod_le_pow_mean hr1 (fun i => (x i : ℝ) / ((Erdos148.u i + 1 : ℕ) : ℝ)) hy_pos
    have hmean_nn : 0 ≤ (∑ i ∈ Finset.range r, (x i : ℝ) / ((Erdos148.u i + 1 : ℕ) : ℝ)) / r := by
      apply div_nonneg
      · exact Finset.sum_nonneg fun i hi => (hy_pos i (Finset.mem_range.mp hi)).le
      · positivity
    have hpow_lt : ((∑ i ∈ Finset.range r, (x i : ℝ) / ((Erdos148.u i + 1 : ℕ) : ℝ)) / r) ^ r < 1 := by
      calc ((∑ i ∈ Finset.range r, (x i : ℝ) / ((Erdos148.u i + 1 : ℕ) : ℝ)) / r) ^ r
          < 1 ^ r := pow_lt_pow_left₀ hmean_lt hmean_nn hr0
        _ = 1 := one_pow r
    have hprod_lt : ∏ i ∈ Finset.range r, (x i : ℝ) / ((Erdos148.u i + 1 : ℕ) : ℝ) < 1 :=
      lt_of_le_of_lt hamgm hpow_lt
    rw [Finset.prod_div_distrib] at hprod_lt
    have hden_eq : ∏ i ∈ Finset.range r, ((Erdos148.u i + 1 : ℕ) : ℝ) = (Erdos148.u r : ℝ) := by
      exact_mod_cast sylvester_prod r
    rw [hden_eq, div_lt_one (by exact_mod_cast u_pos r)] at hprod_lt
    have hprod_nat_lt : ∏ i ∈ Finset.range r, x i < Erdos148.u r := by
      have : ((∏ i ∈ Finset.range r, x i : ℕ) : ℝ) < (Erdos148.u r : ℝ) := by
        push_cast; exact hprod_lt
      exact_mod_cast this
    have hgap := rat_one_sub_sum_ge_inv_prod r x hpos hlt
    have hprod_q_pos : (0 : ℚ) < (∏ i ∈ Finset.range r, x i : ℕ) := by
      exact_mod_cast Finset.prod_pos fun i hi => hpos i (Finset.mem_range.mp hi)
    have hinv_lt : (1 : ℚ) / Erdos148.u r < (1 : ℚ) / (∏ i ∈ Finset.range r, x i : ℕ) := by
      apply one_div_lt_one_div_of_lt hprod_q_pos
      exact_mod_cast hprod_nat_lt
    linarith

/- Section 3: Elementary divisor bound `τ(N) ≤ C_δ N^δ` -/

lemma card_divisors_eq_prod_primeFactors (N : ℕ) (hN : N ≠ 0) :
    N.divisors.card = ∏ p ∈ N.primeFactors, (N.factorization p + 1) := by
  exact Nat.card_divisors hN

lemma add_one_le_two_pow (e : ℕ) : e + 1 ≤ 2 ^ e := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [pow_succ]
    omega

lemma divisor_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → (N.divisors.card : ℝ) ≤ C * (N : ℝ) ^ δ := by
  set α : ℝ := min 1 (δ * Real.log 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hα_pos : 0 < α := lt_min zero_lt_one (mul_pos hδ hlog2)
  have hα_le1 : α ≤ 1 := min_le_left _ _
  have hα_le : α ≤ δ * Real.log 2 := min_le_right _ _
  set M : ℝ := 1 / α
  have hM_ge1 : 1 ≤ M := by
    rw [one_le_div hα_pos]
    exact hα_le1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  set B : ℕ := ⌈(2 : ℝ) ^ (1 / δ)⌉₊ + 1
  refine ⟨M ^ B, pow_pos hM_pos B, ?_⟩
  intro N hN
  have hN0 : N ≠ 0 := hN.ne'
  have hfac_prod : (N : ℝ) = ∏ p ∈ N.primeFactors, (p : ℝ) ^ (N.factorization p) := by
    have h := Nat.prod_factorization_pow_eq_self hN0
    rw [Finsupp.prod, Nat.support_factorization] at h
    exact_mod_cast h.symm
  have hNrpow : (N : ℝ) ^ δ = ∏ p ∈ N.primeFactors, ((p : ℝ) ^ (N.factorization p)) ^ δ := by
    conv_lhs => rw [hfac_prod]
    rw [Real.finsetProd_rpow]
    intro p _; positivity
  have hcard : (N.divisors.card : ℝ) = ∏ p ∈ N.primeFactors, ((N.factorization p + 1 : ℕ) : ℝ) := by
    exact_mod_cast card_divisors_eq_prod_primeFactors N hN0
  rw [hcard, hNrpow]
  have hterm_le_M : ∀ p ∈ N.primeFactors,
      ((N.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ (N.factorization p)) ^ δ ≤ M := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    set e := N.factorization p
    have hden_pos : 0 < ((p : ℝ) ^ e) ^ δ := by positivity
    rw [div_le_iff₀ hden_pos]
    have h1 : (2 : ℝ) ^ ((e : ℝ) * δ) ≤ ((p : ℝ) ^ e) ^ δ := by
      rw [← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul (by positivity)]
      exact Real.rpow_le_rpow (by norm_num) hp2 (by positivity)
    have h2 : Real.exp ((e : ℝ) * α) ≤ (2 : ℝ) ^ ((e : ℝ) * δ) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      apply Real.exp_le_exp.mpr
      have : (e : ℝ) * α ≤ (e : ℝ) * (δ * Real.log 2) :=
        mul_le_mul_of_nonneg_left hα_le (Nat.cast_nonneg e)
      linarith
    have h3 : (e : ℝ) * α + 1 ≤ Real.exp ((e : ℝ) * α) := Real.add_one_le_exp _
    have h4 : α * ((e + 1 : ℕ) : ℝ) ≤ (e : ℝ) * α + 1 := by
      push_cast
      nlinarith
    have h5 : α * ((e + 1 : ℕ) : ℝ) ≤ ((p : ℝ) ^ e) ^ δ := le_trans h4 (le_trans h3 (le_trans h2 h1))
    calc ((e + 1 : ℕ) : ℝ) = (1 / α) * (α * ((e + 1 : ℕ) : ℝ)) := by field_simp [hα_pos.ne']
      _ ≤ M * ((p : ℝ) ^ e) ^ δ := mul_le_mul_of_nonneg_left h5 (by positivity)
  have hterm_le_1 : ∀ p ∈ N.primeFactors, B ≤ p →
      ((N.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ (N.factorization p)) ^ δ ≤ 1 := by
    intro p hp hpB
    set e := N.factorization p
    have hp_pos : (0 : ℝ) < (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    have hden_pos : 0 < ((p : ℝ) ^ e) ^ δ := by positivity
    rw [div_le_one hden_pos]
    have hp_ge : (2 : ℝ) ^ (1 / δ) ≤ (p : ℝ) := by
      have h1 : (2 : ℝ) ^ (1 / δ) ≤ (⌈(2 : ℝ) ^ (1 / δ)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈(2 : ℝ) ^ (1 / δ)⌉₊ : ℝ) ≤ (B : ℝ) := by
        exact_mod_cast Nat.le_succ _
      have h3 : (B : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpB
      linarith
    have hpδ : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (1 / δ)) ^ δ := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hδ.ne', Real.rpow_one]
        _ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hp_ge hδ.le
    calc ((e + 1 : ℕ) : ℝ) ≤ ((2 ^ e : ℕ) : ℝ) := by exact_mod_cast add_one_le_two_pow e
      _ = (2 : ℝ) ^ e := by push_cast; rfl
      _ ≤ ((p : ℝ) ^ δ) ^ e := pow_le_pow_left₀ (by norm_num) hpδ e
      _ = ((p : ℝ) ^ e) ^ δ := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
              ← Real.rpow_mul (by positivity), mul_comm]
  have hprod_pos : 0 < ∏ p ∈ N.primeFactors, ((p : ℝ) ^ (N.factorization p)) ^ δ := by
    apply Finset.prod_pos
    intro p hp
    have : 0 < (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    positivity
  rw [← div_le_iff₀ hprod_pos, ← Finset.prod_div_distrib]
  set f : ℕ → ℝ := fun p => ((N.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ (N.factorization p)) ^ δ
  rw [← Finset.prod_filter_mul_prod_filter_not N.primeFactors (fun p => p < B) f]
  have hbig : ∏ p ∈ N.primeFactors.filter (fun p => ¬ p < B), f p ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro p _; positivity
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact hterm_le_1 p hp.1 (Nat.le_of_not_lt hp.2)
  have hsmall : ∏ p ∈ N.primeFactors.filter (fun p => p < B), f p ≤ M ^ B := by
    have hcard_le : (N.primeFactors.filter (fun p => p < B)).card ≤ B := by
      calc (N.primeFactors.filter (fun p => p < B)).card
          ≤ (Finset.range B).card := by
            apply Finset.card_le_card
            intro p hp
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
        _ = B := Finset.card_range B
    calc ∏ p ∈ N.primeFactors.filter (fun p => p < B), f p
        ≤ ∏ _p ∈ N.primeFactors.filter (fun p => p < B), M := by
          apply Finset.prod_le_prod₀
          · intro p _; positivity
          · intro p hp; exact hterm_le_M p (Finset.mem_filter.mp hp).1
      _ = M ^ (N.primeFactors.filter (fun p => p < B)).card := by
          rw [Finset.prod_const]
      _ ≤ M ^ B := pow_le_pow_right₀ hM_ge1 hcard_le
  have hsmall_nn : 0 ≤ ∏ p ∈ N.primeFactors.filter (fun p => p < B), f p := by
    apply Finset.prod_nonneg; intro p _; positivity
  calc (∏ p ∈ N.primeFactors.filter (fun p => p < B), f p) *
        (∏ p ∈ N.primeFactors.filter (fun p => ¬ p < B), f p)
      ≤ (∏ p ∈ N.primeFactors.filter (fun p => p < B), f p) * 1 :=
        mul_le_mul_of_nonneg_left hbig hsmall_nn
    _ = ∏ p ∈ N.primeFactors.filter (fun p => p < B), f p := mul_one _
    _ ≤ M ^ B := hsmall

/- Section 4: Counting 3-term Egyptian fractions -/

lemma finite_and_ncard_le_of_injOn {α β : Type*} {s : Set α} {F : Finset β} {f : α → β}
    (hmaps : ∀ x ∈ s, f x ∈ F) (hinj : Set.InjOn f s) :
    s.Finite ∧ s.ncard ≤ F.card := by
  have himg : f '' s ⊆ (F : Set β) := by
    rintro _ ⟨x, hx, rfl⟩
    exact hmaps x hx
  have hfin_img : (f '' s).Finite := F.finite_toSet.subset himg
  have hfin : s.Finite := hfin_img.of_finite_image hinj
  refine ⟨hfin, ?_⟩
  rw [← Set.InjOn.ncard_image hinj]
  calc (f '' s).ncard ≤ (F : Set β).ncard := Set.ncard_le_ncard himg F.finite_toSet
    _ = F.card := Set.ncard_coe_finset F

lemma div_pos_of_dvd_of_pos {a b : ℕ} (hdvd : a ∣ b) (hb : 0 < b) : 0 < b / a := by
  have hmul : a * (b / a) = b := Nat.mul_div_cancel' hdvd
  exact Nat.pos_of_mul_pos_left (hmul.symm ▸ hb)

def pairsLe (M : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 M).biUnion fun t => t.divisors.image fun p => (p, t / p)

lemma mem_pairsLe_of_mul_le {M p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hmul : p * q ≤ M) :
    (p, q) ∈ pairsLe M := by
  rw [pairsLe, Finset.mem_biUnion]
  refine ⟨p * q, Finset.mem_Icc.mpr ⟨by nlinarith, hmul⟩, ?_⟩
  rw [Finset.mem_image]
  refine ⟨p, Nat.mem_divisors.mpr ⟨dvd_mul_right p q, by positivity⟩, ?_⟩
  simp [Nat.mul_div_cancel_left q hp]

lemma pairsLe_mem_bounds {M p q : ℕ} (h : (p, q) ∈ pairsLe M) :
    1 ≤ p ∧ 1 ≤ q ∧ p * q ≤ M := by
  rw [pairsLe, Finset.mem_biUnion] at h
  rcases h with ⟨t, ht, hmem⟩
  rw [Finset.mem_Icc] at ht
  rw [Finset.mem_image] at hmem
  rcases hmem with ⟨p', hp', heq⟩
  simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨hp_eq, hq_eq⟩
  rw [Nat.mem_divisors] at hp'
  have hp1 : 1 ≤ p := hp_eq ▸ Nat.pos_of_dvd_of_pos hp'.1 ht.1
  have hq1 : 1 ≤ q := hq_eq ▸ div_pos_of_dvd_of_pos hp'.1 ht.1
  have hmul : p * q = t := by rw [← hp_eq, ← hq_eq]; exact Nat.mul_div_cancel' hp'.1
  exact ⟨hp1, hq1, by omega⟩

lemma card_pairsLe_le (M : ℕ) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (hdiv : ∀ N : ℕ, 0 < N → (N.divisors.card : ℝ) ≤ C * (N : ℝ) ^ δ) :
    ((pairsLe M).card : ℝ) ≤ C * (M : ℝ) * (M : ℝ) ^ δ := by
  have h1 : (pairsLe M).card ≤ ∑ t ∈ Finset.Icc 1 M, t.divisors.card := by
    calc (pairsLe M).card
        ≤ ∑ t ∈ Finset.Icc 1 M, (t.divisors.image fun p => (p, t / p)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ t ∈ Finset.Icc 1 M, t.divisors.card := by
          apply Finset.sum_le_sum
          intro t _
          exact Finset.card_image_le
  have h2 : ((pairsLe M).card : ℝ) ≤ ∑ t ∈ Finset.Icc 1 M, (t.divisors.card : ℝ) := by
    exact_mod_cast h1
  calc ((pairsLe M).card : ℝ)
      ≤ ∑ t ∈ Finset.Icc 1 M, (t.divisors.card : ℝ) := h2
    _ ≤ ∑ _t ∈ Finset.Icc 1 M, (C * (M : ℝ) ^ δ) := by
        apply Finset.sum_le_sum
        intro t ht
        rw [Finset.mem_Icc] at ht
        calc (t.divisors.card : ℝ) ≤ C * (t : ℝ) ^ δ := hdiv t ht.1
          _ ≤ C * (M : ℝ) ^ δ := by
              apply mul_le_mul_of_nonneg_left _ hC.le
              exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast ht.2) hδ.le
    _ = ((Finset.Icc 1 M).card : ℝ) * (C * (M : ℝ) ^ δ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = C * (M : ℝ) * (M : ℝ) ^ δ := by
        rw [Nat.card_Icc]
        simp only [add_tsub_cancel_right]
        ring

def sols3 (m n : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {t | 1 ≤ t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧
    (1 : ℚ) / t.1 + 1 / t.2.1 + 1 / t.2.2 = (m : ℚ) / n}

structure Key3 where
  k₁ : ℕ
  ac : ℕ
  a2 : ℕ
  p : ℕ
  q : ℕ
  deriving DecidableEq

structure TagKey3 where
  tag : ℕ
  key : Key3
  D : ℕ
  deriving DecidableEq

def baseKeys3 (n M : ℕ) : Finset Key3 :=
  (n ^ 2).divisors.biUnion fun k₁ =>
    let n' := n / Nat.gcd n k₁
    n'.divisors.biUnion fun ac =>
      (n' / ac).divisors.biUnion fun a2 =>
        (pairsLe M).image fun pq => ⟨k₁, ac, a2, pq.1, pq.2⟩

def targetA3 (n : ℕ) (key : Key3) : ℕ :=
  let n' := n / Nat.gcd n key.k₁
  let a3 := (n' / key.ac) / key.a2
  n * (key.a2 * key.p + a3 * key.q)

def targetB3 (m n : ℕ) (key : Key3) : ℕ :=
  let s := n ^ 2 / key.k₁
  n * ((key.ac * key.p) * m * (key.a2 * key.q) ^ 2 + s)

def targetC3 (m n : ℕ) (key : Key3) : ℕ :=
  let n' := n / Nat.gcd n key.k₁
  let a3 := (n' / key.ac) / key.a2
  let s := n ^ 2 / key.k₁
  n * ((key.ac * key.p) * m * (a3 * key.q) ^ 2 + s)

def finset3 (m n M : ℕ) : Finset TagKey3 :=
  (baseKeys3 n M).biUnion fun key =>
    ((targetA3 n key).divisors.image fun D => ⟨0, key, D⟩) ∪
    ((targetB3 m n key).divisors.image fun D => ⟨1, key, D⟩) ∪
    ((targetC3 m n key).divisors.image fun D => ⟨2, key, D⟩)

lemma baseKeys3_mem_props {n M : ℕ} {key : Key3} (hn : 1 ≤ n)
    (h : key ∈ baseKeys3 n M) :
    1 ≤ key.k₁ ∧ key.k₁ ∣ n ^ 2 ∧
    let n' := n / Nat.gcd n key.k₁
    1 ≤ n' ∧ n' ≤ n ∧
    1 ≤ key.ac ∧ key.ac ∣ n' ∧
    1 ≤ key.a2 ∧ key.a2 ∣ n' / key.ac ∧
    1 ≤ (n' / key.ac) / key.a2 ∧ (n' / key.ac) / key.a2 ≤ n ∧
    1 ≤ key.p ∧ 1 ≤ key.q ∧ key.p * key.q ≤ M := by
  simp only [baseKeys3, Finset.mem_biUnion, Finset.mem_image, Prod.exists] at h
  rcases h with ⟨k₁', hk₁', ac', hac', a2', ha2', p', q', hpq', heq⟩
  subst heq
  rw [Nat.mem_divisors] at hk₁' hac' ha2'
  have hk₁_pos : 1 ≤ k₁' := Nat.pos_of_dvd_of_pos hk₁'.1 (by positivity)
  set n' := n / Nat.gcd n k₁'
  have hn'_pos : 1 ≤ n' := div_pos_of_dvd_of_pos (Nat.gcd_dvd_left n k₁') hn
  have hn'_le : n' ≤ n := Nat.div_le_self n _
  have hac_pos : 1 ≤ ac' := Nat.pos_of_dvd_of_pos hac'.1 hn'_pos
  have hn''_pos : 1 ≤ n' / ac' := div_pos_of_dvd_of_pos hac'.1 hn'_pos
  have ha2_pos : 1 ≤ a2' := Nat.pos_of_dvd_of_pos ha2'.1 hn''_pos
  have ha3_pos : 1 ≤ (n' / ac') / a2' := div_pos_of_dvd_of_pos ha2'.1 hn''_pos
  have ha3_le : (n' / ac') / a2' ≤ n :=
    le_trans (Nat.div_le_self _ _) (le_trans (Nat.div_le_self _ _) hn'_le)
  have hpq := pairsLe_mem_bounds hpq'
  exact ⟨hk₁_pos, hk₁'.1, hn'_pos, hn'_le, hac_pos, hac'.1, ha2_pos, ha2'.1, ha3_pos, ha3_le, hpq⟩

lemma card_baseKeys3_le (n M : ℕ) (hn : 1 ≤ n) {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (hdiv : ∀ N : ℕ, 0 < N → (N.divisors.card : ℝ) ≤ C * (N : ℝ) ^ δ) :
    ((baseKeys3 n M).card : ℝ) ≤
      C ^ 4 * (n : ℝ) ^ (4 * δ) * (M : ℝ) * (M : ℝ) ^ δ := by
  have hstep : (baseKeys3 n M).card ≤
      ∑ k₁ ∈ (n ^ 2).divisors,
        ∑ ac ∈ (n / Nat.gcd n k₁).divisors,
          ∑ _a2 ∈ ((n / Nat.gcd n k₁) / ac).divisors,
            (pairsLe M).card := by
    unfold baseKeys3
    refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun k₁ _ => ?_)
    refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun ac _ => ?_)
    refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun a2 _ => ?_)
    exact Finset.card_image_le
  have hR : ((baseKeys3 n M).card : ℝ) ≤
      ∑ k₁ ∈ (n ^ 2).divisors,
        ∑ ac ∈ (n / Nat.gcd n k₁).divisors,
          ∑ _a2 ∈ ((n / Nat.gcd n k₁) / ac).divisors,
            ((pairsLe M).card : ℝ) := by
    exact_mod_cast hstep
  have hinner1 : ∀ k₁ ∈ (n ^ 2).divisors, ∀ ac ∈ (n / Nat.gcd n k₁).divisors,
      ∑ _a2 ∈ ((n / Nat.gcd n k₁) / ac).divisors, ((pairsLe M).card : ℝ) ≤
        (C * (n : ℝ) ^ δ) * ((pairsLe M).card : ℝ) := by
    intro k₁ _ ac hac
    rw [Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    set n' := n / Nat.gcd n k₁
    have hn'_pos : 0 < n' := div_pos_of_dvd_of_pos (Nat.gcd_dvd_left n k₁) hn
    have hq_pos : 0 < n' / ac := div_pos_of_dvd_of_pos (Nat.mem_divisors.mp hac).1 hn'_pos
    have hq_le : n' / ac ≤ n := le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)
    calc ((n' / ac).divisors.card : ℝ) ≤ C * ((n' / ac : ℕ) : ℝ) ^ δ := hdiv _ hq_pos
      _ ≤ C * (n : ℝ) ^ δ := by
          apply mul_le_mul_of_nonneg_left _ hC.le
          exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hq_le) hδ.le
  have hinner2 : ∀ k₁ ∈ (n ^ 2).divisors,
      ∑ ac ∈ (n / Nat.gcd n k₁).divisors,
        ∑ _a2 ∈ ((n / Nat.gcd n k₁) / ac).divisors, ((pairsLe M).card : ℝ) ≤
          (C * (n : ℝ) ^ δ) * ((C * (n : ℝ) ^ δ) * ((pairsLe M).card : ℝ)) := by
    intro k₁ hk₁
    calc ∑ ac ∈ (n / Nat.gcd n k₁).divisors,
            ∑ _a2 ∈ ((n / Nat.gcd n k₁) / ac).divisors, ((pairsLe M).card : ℝ)
        ≤ ∑ _ac ∈ (n / Nat.gcd n k₁).divisors, ((C * (n : ℝ) ^ δ) * ((pairsLe M).card : ℝ)) :=
          Finset.sum_le_sum fun ac hac => hinner1 k₁ hk₁ ac hac
      _ = ((n / Nat.gcd n k₁).divisors.card : ℝ) * ((C * (n : ℝ) ^ δ) * ((pairsLe M).card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C * (n : ℝ) ^ δ) * ((C * (n : ℝ) ^ δ) * ((pairsLe M).card : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          set n' := n / Nat.gcd n k₁
          have hn'_pos : 0 < n' := div_pos_of_dvd_of_pos (Nat.gcd_dvd_left n k₁) hn
          calc (n'.divisors.card : ℝ) ≤ C * (n' : ℝ) ^ δ := hdiv _ hn'_pos
            _ ≤ C * (n : ℝ) ^ δ := by
                apply mul_le_mul_of_nonneg_left _ hC.le
                exact Real.rpow_le_rpow (Nat.cast_nonneg _)
                  (by exact_mod_cast Nat.div_le_self n _) hδ.le
  have houter : ((baseKeys3 n M).card : ℝ) ≤
      ((n ^ 2).divisors.card : ℝ) * ((C * (n : ℝ) ^ δ) * ((C * (n : ℝ) ^ δ) * ((pairsLe M).card : ℝ))) := by
    calc ((baseKeys3 n M).card : ℝ)
        ≤ ∑ k₁ ∈ (n ^ 2).divisors,
            ∑ ac ∈ (n / Nat.gcd n k₁).divisors,
              ∑ _a2 ∈ ((n / Nat.gcd n k₁) / ac).divisors, ((pairsLe M).card : ℝ) := hR
      _ ≤ ∑ _k₁ ∈ (n ^ 2).divisors,
            ((C * (n : ℝ) ^ δ) * ((C * (n : ℝ) ^ δ) * ((pairsLe M).card : ℝ))) :=
          Finset.sum_le_sum fun k₁ hk₁ => hinner2 k₁ hk₁
      _ = ((n ^ 2).divisors.card : ℝ) *
            ((C * (n : ℝ) ^ δ) * ((C * (n : ℝ) ^ δ) * ((pairsLe M).card : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hn2 : ((n ^ 2).divisors.card : ℝ) ≤ C * (n : ℝ) ^ (2 * δ) := by
    calc ((n ^ 2).divisors.card : ℝ) ≤ C * ((n ^ 2 : ℕ) : ℝ) ^ δ := hdiv (n ^ 2) (by positivity)
      _ = C * (n : ℝ) ^ (2 * δ) := by
          rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
          norm_num
  have hpairs := card_pairsLe_le M hδ hC hdiv
  have hmul_bound :
      ((n ^ 2).divisors.card : ℝ) * ((C * (n : ℝ) ^ δ) * ((C * (n : ℝ) ^ δ) * ((pairsLe M).card : ℝ))) ≤
        (C * (n : ℝ) ^ (2 * δ)) * ((C * (n : ℝ) ^ δ) * ((C * (n : ℝ) ^ δ) * (C * (M : ℝ) * (M : ℝ) ^ δ))) := by
    gcongr
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hrpow_combine : (n : ℝ) ^ (2 * δ) * (n : ℝ) ^ δ * (n : ℝ) ^ δ = (n : ℝ) ^ (4 * δ) := by
    rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    congr 1; ring
  calc ((baseKeys3 n M).card : ℝ)
      ≤ (C * (n : ℝ) ^ (2 * δ)) * ((C * (n : ℝ) ^ δ) * ((C * (n : ℝ) ^ δ) * (C * (M : ℝ) * (M : ℝ) ^ δ))) :=
        le_trans houter hmul_bound
    _ = C ^ 4 * ((n : ℝ) ^ (2 * δ) * (n : ℝ) ^ δ * (n : ℝ) ^ δ) * (M : ℝ) * (M : ℝ) ^ δ := by ring
    _ = C ^ 4 * (n : ℝ) ^ (4 * δ) * (M : ℝ) * (M : ℝ) ^ δ := by rw [hrpow_combine]

lemma card_finset3_le (m n M : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≤ 3 * n) (hM : M ≤ 3 * n)
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (hdiv : ∀ N : ℕ, 0 < N → (N.divisors.card : ℝ) ≤ C * (N : ℝ) ^ δ) :
    ((finset3 m n M).card : ℝ) ≤
      3 * C ^ 5 * (82 : ℝ) ^ δ * (n : ℝ) ^ (12 * δ) * (M : ℝ) * (M : ℝ) ^ δ := by
  have h1 : (finset3 m n M).card ≤ ∑ key ∈ baseKeys3 n M,
      ((targetA3 n key).divisors.card + (targetB3 m n key).divisors.card + (targetC3 m n key).divisors.card) := by
    unfold finset3
    refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun key _ => ?_)
    have hAB := Finset.card_union_le
      (((targetA3 n key).divisors.image fun D => (⟨0, key, D⟩ : TagKey3)) ∪
        ((targetB3 m n key).divisors.image fun D => (⟨1, key, D⟩ : TagKey3)))
      ((targetC3 m n key).divisors.image fun D => (⟨2, key, D⟩ : TagKey3))
    have hA := Finset.card_union_le
      ((targetA3 n key).divisors.image fun D => (⟨0, key, D⟩ : TagKey3))
      ((targetB3 m n key).divisors.image fun D => (⟨1, key, D⟩ : TagKey3))
    have hiA : ((targetA3 n key).divisors.image fun D => (⟨0, key, D⟩ : TagKey3)).card ≤
        (targetA3 n key).divisors.card := Finset.card_image_le
    have hiB : ((targetB3 m n key).divisors.image fun D => (⟨1, key, D⟩ : TagKey3)).card ≤
        (targetB3 m n key).divisors.card := Finset.card_image_le
    have hiC : ((targetC3 m n key).divisors.image fun D => (⟨2, key, D⟩ : TagKey3)).card ≤
        (targetC3 m n key).divisors.card := Finset.card_image_le
    omega
  have hR : ((finset3 m n M).card : ℝ) ≤ ∑ key ∈ baseKeys3 n M,
      (((targetA3 n key).divisors.card : ℝ) + ((targetB3 m n key).divisors.card : ℝ) +
        ((targetC3 m n key).divisors.card : ℝ)) := by
    exact_mod_cast h1
  have htarget_bound : ∀ key ∈ baseKeys3 n M,
      (((targetA3 n key).divisors.card : ℝ) + ((targetB3 m n key).divisors.card : ℝ) +
        ((targetC3 m n key).divisors.card : ℝ)) ≤
          3 * (C * (82 : ℝ) ^ δ * (n : ℝ) ^ (8 * δ)) := by
    intro key hkey
    have hp := baseKeys3_mem_props hn hkey
    rcases hp with ⟨hk₁_pos, hk₁_dvd, hn'_pos, hn'_le, hac_pos, hac_dvd, ha2_pos, ha2_dvd,
      ha3_pos, ha3_le, hp1, hq1, hpq_le⟩
    set n' := n / Nat.gcd n key.k₁
    set a3 := (n' / key.ac) / key.a2
    set s := n ^ 2 / key.k₁
    have hs_pos : 1 ≤ s := div_pos_of_dvd_of_pos hk₁_dvd (by positivity)
    have hs_le : s ≤ n ^ 2 := Nat.div_le_self _ _
    have hac_le : key.ac ≤ n := le_trans (Nat.le_of_dvd hn'_pos hac_dvd) hn'_le
    have hn''_pos : 0 < n' / key.ac := div_pos_of_dvd_of_pos hac_dvd hn'_pos
    have ha2_le : key.a2 ≤ n :=
      le_trans (Nat.le_of_dvd hn''_pos ha2_dvd) (le_trans (Nat.div_le_self _ _) hn'_le)
    have hp_le : key.p ≤ 3 * n :=
      le_trans (Nat.le_mul_of_pos_right key.p hq1) (le_trans hpq_le hM)
    have hq_le : key.q ≤ 3 * n :=
      le_trans (Nat.le_mul_of_pos_left key.q hp1) (le_trans hpq_le hM)
    have hA_pos : 0 < targetA3 n key := by
      change 0 < n * (key.a2 * key.p + a3 * key.q); positivity
    have hB_pos : 0 < targetB3 m n key := by
      change 0 < n * ((key.ac * key.p) * m * (key.a2 * key.q) ^ 2 + s); positivity
    have hC_pos : 0 < targetC3 m n key := by
      change 0 < n * ((key.ac * key.p) * m * (a3 * key.q) ^ 2 + s); positivity
    have hacp : key.ac * key.p ≤ 3 * n ^ 2 := calc
      key.ac * key.p ≤ n * (3 * n) := Nat.mul_le_mul hac_le hp_le
      _ = 3 * n ^ 2 := by ring
    have ha2p : key.a2 * key.p ≤ 3 * n ^ 2 := calc
      key.a2 * key.p ≤ n * (3 * n) := Nat.mul_le_mul ha2_le hp_le
      _ = 3 * n ^ 2 := by ring
    have ha2q : key.a2 * key.q ≤ 3 * n ^ 2 := calc
      key.a2 * key.q ≤ n * (3 * n) := Nat.mul_le_mul ha2_le hq_le
      _ = 3 * n ^ 2 := by ring
    have ha3q : a3 * key.q ≤ 3 * n ^ 2 := calc
      a3 * key.q ≤ n * (3 * n) := Nat.mul_le_mul ha3_le hq_le
      _ = 3 * n ^ 2 := by ring
    have hn38 : n ^ 3 ≤ n ^ 8 := Nat.pow_le_pow_right hn (by decide)
    have hA_le : targetA3 n key ≤ 82 * n ^ 8 := by
      change n * (key.a2 * key.p + a3 * key.q) ≤ 82 * n ^ 8
      calc n * (key.a2 * key.p + a3 * key.q)
          ≤ n * (3 * n ^ 2 + 3 * n ^ 2) := Nat.mul_le_mul_left n (Nat.add_le_add ha2p ha3q)
        _ = 6 * n ^ 3 := by ring
        _ ≤ 82 * n ^ 8 := Nat.mul_le_mul (by decide) hn38
    have hB_le : targetB3 m n key ≤ 82 * n ^ 8 := by
      change n * ((key.ac * key.p) * m * (key.a2 * key.q) ^ 2 + s) ≤ 82 * n ^ 8
      have hsq : (key.a2 * key.q) ^ 2 ≤ 9 * n ^ 4 := calc
        (key.a2 * key.q) ^ 2 ≤ (3 * n ^ 2) ^ 2 := Nat.pow_le_pow_left ha2q 2
        _ = 9 * n ^ 4 := by ring
      have hprod1 : (key.ac * key.p) * m ≤ 9 * n ^ 3 := calc
        (key.ac * key.p) * m ≤ (3 * n ^ 2) * (3 * n) := Nat.mul_le_mul hacp hmn
        _ = 9 * n ^ 3 := by ring
      have hprod2 : (key.ac * key.p) * m * (key.a2 * key.q) ^ 2 ≤ 81 * n ^ 7 := calc
        (key.ac * key.p) * m * (key.a2 * key.q) ^ 2 ≤ (9 * n ^ 3) * (9 * n ^ 4) :=
          Nat.mul_le_mul hprod1 hsq
        _ = 81 * n ^ 7 := by ring
      calc n * ((key.ac * key.p) * m * (key.a2 * key.q) ^ 2 + s)
          ≤ n * (81 * n ^ 7 + n ^ 2) := Nat.mul_le_mul_left n (Nat.add_le_add hprod2 hs_le)
        _ = 81 * n ^ 8 + n ^ 3 := by ring
        _ ≤ 81 * n ^ 8 + n ^ 8 := Nat.add_le_add_left hn38 _
        _ = 82 * n ^ 8 := by ring
    have hC_le : targetC3 m n key ≤ 82 * n ^ 8 := by
      change n * ((key.ac * key.p) * m * (a3 * key.q) ^ 2 + s) ≤ 82 * n ^ 8
      have hsq : (a3 * key.q) ^ 2 ≤ 9 * n ^ 4 := calc
        (a3 * key.q) ^ 2 ≤ (3 * n ^ 2) ^ 2 := Nat.pow_le_pow_left ha3q 2
        _ = 9 * n ^ 4 := by ring
      have hprod1 : (key.ac * key.p) * m ≤ 9 * n ^ 3 := calc
        (key.ac * key.p) * m ≤ (3 * n ^ 2) * (3 * n) := Nat.mul_le_mul hacp hmn
        _ = 9 * n ^ 3 := by ring
      have hprod2 : (key.ac * key.p) * m * (a3 * key.q) ^ 2 ≤ 81 * n ^ 7 := calc
        (key.ac * key.p) * m * (a3 * key.q) ^ 2 ≤ (9 * n ^ 3) * (9 * n ^ 4) :=
          Nat.mul_le_mul hprod1 hsq
        _ = 81 * n ^ 7 := by ring
      calc n * ((key.ac * key.p) * m * (a3 * key.q) ^ 2 + s)
          ≤ n * (81 * n ^ 7 + n ^ 2) := Nat.mul_le_mul_left n (Nat.add_le_add hprod2 hs_le)
        _ = 81 * n ^ 8 + n ^ 3 := by ring
        _ ≤ 81 * n ^ 8 + n ^ 8 := Nat.add_le_add_left hn38 _
        _ = 82 * n ^ 8 := by ring
    have hbound : ∀ T : ℕ, 0 < T → T ≤ 82 * n ^ 8 →
        (T.divisors.card : ℝ) ≤ C * (82 : ℝ) ^ δ * (n : ℝ) ^ (8 * δ) := by
      intro T hT_pos hT_le
      calc (T.divisors.card : ℝ) ≤ C * (T : ℝ) ^ δ := hdiv T hT_pos
        _ ≤ C * ((82 * n ^ 8 : ℕ) : ℝ) ^ δ := by
            apply mul_le_mul_of_nonneg_left _ hC.le
            exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hT_le) hδ.le
        _ = C * (82 : ℝ) ^ δ * (n : ℝ) ^ (8 * δ) := by
            rw [Nat.cast_mul, Nat.cast_pow, Real.mul_rpow (by norm_num) (by positivity),
              ← Real.rpow_natCast (n : ℝ) 8, ← Real.rpow_mul (Nat.cast_nonneg _)]
            push_cast; ring
    have bA := hbound _ hA_pos hA_le
    have bB := hbound _ hB_pos hB_le
    have bC := hbound _ hC_pos hC_le
    linarith
  have hsum_le : ((finset3 m n M).card : ℝ) ≤
      ((baseKeys3 n M).card : ℝ) * (3 * (C * (82 : ℝ) ^ δ * (n : ℝ) ^ (8 * δ))) := by
    calc ((finset3 m n M).card : ℝ)
        ≤ ∑ key ∈ baseKeys3 n M,
            (((targetA3 n key).divisors.card : ℝ) + ((targetB3 m n key).divisors.card : ℝ) +
              ((targetC3 m n key).divisors.card : ℝ)) := hR
      _ ≤ ∑ _key ∈ baseKeys3 n M, (3 * (C * (82 : ℝ) ^ δ * (n : ℝ) ^ (8 * δ))) :=
          Finset.sum_le_sum htarget_bound
      _ = ((baseKeys3 n M).card : ℝ) * (3 * (C * (82 : ℝ) ^ δ * (n : ℝ) ^ (8 * δ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hbase := card_baseKeys3_le n M hn hδ hC hdiv
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hcomb : (n : ℝ) ^ (4 * δ) * (n : ℝ) ^ (8 * δ) = (n : ℝ) ^ (12 * δ) := by
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  calc ((finset3 m n M).card : ℝ)
      ≤ (C ^ 4 * (n : ℝ) ^ (4 * δ) * (M : ℝ) * (M : ℝ) ^ δ) *
          (3 * (C * (82 : ℝ) ^ δ * (n : ℝ) ^ (8 * δ))) :=
        le_trans hsum_le (mul_le_mul_of_nonneg_right hbase (by positivity))
    _ = 3 * C ^ 5 * (82 : ℝ) ^ δ * ((n : ℝ) ^ (4 * δ) * (n : ℝ) ^ (8 * δ)) * (M : ℝ) * (M : ℝ) ^ δ := by
        ring
    _ = 3 * C ^ 5 * (82 : ℝ) ^ δ * (n : ℝ) ^ (12 * δ) * (M : ℝ) * (M : ℝ) ^ δ := by
        rw [hcomb]

/- Algebraic parametrization of a 3-term solution `m/n = 1/x₁ + 1/x₂ + 1/x₃` -/

lemma coprime_self_add_right {a b : ℕ} (h : Nat.Coprime a b) : Nat.Coprime a (a + b) := by
  have hd : Nat.gcd a (a + b) ∣ b :=
    (Nat.dvd_add_right (Nat.gcd_dvd_left a (a + b))).mp (Nat.gcd_dvd_right a (a + b))
  exact Nat.eq_one_of_dvd_one (h ▸ Nat.dvd_gcd (Nat.gcd_dvd_left a (a + b)) hd)

lemma coprime_mul_add {a b : ℕ} (h : Nat.Coprime a b) : Nat.Coprime (a * b) (a + b) := by
  have h1 : Nat.Coprime a (a + b) := coprime_self_add_right h
  have h2 : Nat.Coprime b (a + b) := by
    rw [add_comm]
    exact coprime_self_add_right h.symm
  exact h1.mul_left h2

structure Param3 where
  d : ℕ
  y₂ : ℕ
  y₃ : ℕ
  k : ℕ
  c : ℕ
  d₁ : ℕ
  k₁ : ℕ
  g : ℕ
  n' : ℕ
  k₁' : ℕ
  ac : ℕ
  a2 : ℕ
  a3 : ℕ
  c' : ℕ
  y₂' : ℕ
  y₃' : ℕ
  s : ℕ

def extract3 (n : ℕ) (t : ℕ × ℕ × ℕ) : Param3 :=
  let d := Nat.gcd t.2.1 t.2.2
  let y₂ := t.2.1 / d
  let y₃ := t.2.2 / d
  let k := (n * t.1) / (y₂ * y₃)
  let c := Nat.gcd d k
  let d₁ := d / c
  let k₁ := k / c
  let g := Nat.gcd n k₁
  let n' := n / g
  let k₁' := k₁ / g
  let ac := Nat.gcd n' c
  let a2 := Nat.gcd (n' / ac) y₂
  let a3 := (n' / ac) / a2
  let c' := c / ac
  let y₂' := y₂ / a2
  let y₃' := y₃ / a3
  let s := n ^ 2 / k₁
  ⟨d, y₂, y₃, k, c, d₁, k₁, g, n', k₁', ac, a2, a3, c', y₂', y₃', s⟩

structure Param3Props (m n : ℕ) (t : ℕ × ℕ × ℕ) (P : Param3) : Prop where
  hlt_mn : n < m * t.1
  hle_3n : m * t.1 ≤ 3 * n
  hd_pos : 1 ≤ P.d
  hdy2 : P.d * P.y₂ = t.2.1
  hdy3 : P.d * P.y₃ = t.2.2
  hy2_pos : 1 ≤ P.y₂
  hy3_pos : 1 ≤ P.y₃
  hk_eq : P.k * (P.y₂ * P.y₃) = n * t.1
  hk_pos : 1 ≤ P.k
  hc_pos : 1 ≤ P.c
  hcd1 : P.c * P.d₁ = P.d
  hck1 : P.c * P.k₁ = P.k
  hd1_pos : 1 ≤ P.d₁
  hk1_pos : 1 ≤ P.k₁
  hk1_dvd : P.k₁ ∣ n ^ 2
  hk1s : P.k₁ * P.s = n ^ 2
  hs_pos : 1 ≤ P.s
  hcore : P.c * P.d₁ * m * P.y₂ * P.y₃ = P.d₁ * P.s + n * (P.y₂ + P.y₃)
  hn'_def : P.n' = n / Nat.gcd n P.k₁
  hn'_pos : 1 ≤ P.n'
  ha3_def : P.a3 = (P.n' / P.ac) / P.a2
  hs_def : P.s = n ^ 2 / P.k₁
  hac_dvd : P.ac ∣ P.n'
  ha2_dvd : P.a2 ∣ P.n' / P.ac
  hacc' : P.ac * P.c' = P.c
  ha2y2' : P.a2 * P.y₂' = P.y₂
  ha3y3' : P.a3 * P.y₃' = P.y₃
  hc'_pos : 1 ≤ P.c'
  hy2'_pos : 1 ≤ P.y₂'
  hy3'_pos : 1 ≤ P.y₃'
  hx1_eq : t.1 = P.k₁' * P.c' * P.y₂' * P.y₃'
  hk1'_pos : 1 ≤ P.k₁'

lemma extract3_props {m n : ℕ} {t : ℕ × ℕ × ℕ} (hn : 1 ≤ n)
    (hsol : t ∈ sols3 m n) : Param3Props m n t (extract3 n t) := by
  rcases t with ⟨x₁, x₂, x₃⟩
  rcases hsol with ⟨hx1, hx12, hx23, heq⟩
  dsimp only at hx1 hx12 hx23 heq
  have hx2 : 1 ≤ x₂ := le_trans hx1 hx12
  have hx3 : 1 ≤ x₃ := le_trans hx2 hx23
  have hx1q : (0 : ℚ) < x₁ := by exact_mod_cast hx1
  have hx2q : (0 : ℚ) < x₂ := by exact_mod_cast hx2
  have hx3q : (0 : ℚ) < x₃ := by exact_mod_cast hx3
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hlt_mn : n < m * x₁ := by
    have h1 : (1 : ℚ) / x₁ < (m : ℚ) / n := by
      have : (0 : ℚ) < 1 / x₂ + 1 / x₃ := by positivity
      linarith
    rw [div_lt_div_iff₀ hx1q hnq] at h1
    exact_mod_cast (by linarith : (n : ℚ) < m * x₁)
  have hle_3n : m * x₁ ≤ 3 * n := by
    have h2 : (1 : ℚ) / x₂ ≤ 1 / x₁ := one_div_le_one_div_of_le hx1q (by exact_mod_cast hx12)
    have h3 : (1 : ℚ) / x₃ ≤ 1 / x₁ :=
      one_div_le_one_div_of_le hx1q (by exact_mod_cast le_trans hx12 hx23)
    have hsum : (m : ℚ) / n ≤ 3 / x₁ := by
      have h3eq : (1 : ℚ) / x₁ + 1 / x₁ + 1 / x₁ = 3 / x₁ := by ring
      linarith
    rw [div_le_div_iff₀ hnq hx1q] at hsum
    exact_mod_cast (by linarith : (m : ℚ) * x₁ ≤ 3 * n)
  set d := Nat.gcd x₂ x₃
  have hd_pos : 1 ≤ d := Nat.gcd_pos_of_pos_left x₃ hx2
  set y₂ := x₂ / d
  set y₃ := x₃ / d
  have hdy2 : d * y₂ = x₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left x₂ x₃)
  have hdy3 : d * y₃ = x₃ := Nat.mul_div_cancel' (Nat.gcd_dvd_right x₂ x₃)
  have hy2_pos : 1 ≤ y₂ := div_pos_of_dvd_of_pos (Nat.gcd_dvd_left x₂ x₃) hx2
  have hy3_pos : 1 ≤ y₃ := div_pos_of_dvd_of_pos (Nat.gcd_dvd_right x₂ x₃) hx3
  have hcop_y : Nat.Coprime y₂ y₃ := Nat.coprime_div_gcd_div_gcd hd_pos
  have hu_eq : (m * x₁ - n) * d * (y₂ * y₃) = n * x₁ * (y₂ + y₃) := by
    have hq : ((m : ℚ) * x₁ - n) * d * (y₂ * y₃) = n * x₁ * (y₂ + y₃) := by
      have hx2d : (x₂ : ℚ) = d * y₂ := by exact_mod_cast hdy2.symm
      have hx3d : (x₃ : ℚ) = d * y₃ := by exact_mod_cast hdy3.symm
      have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      have hy2q : (y₂ : ℚ) ≠ 0 := by exact_mod_cast (by omega : y₂ ≠ 0)
      have hy3q : (y₃ : ℚ) ≠ 0 := by exact_mod_cast (by omega : y₃ ≠ 0)
      rw [hx2d, hx3d] at heq
      field_simp [hx1q.ne', hnq.ne', hdq, hy2q, hy3q] at heq
      linarith
    have hcast : (((m * x₁ - n) * d * (y₂ * y₃) : ℕ) : ℚ) = ((n * x₁ * (y₂ + y₃) : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub hlt_mn.le]
      exact hq
    exact_mod_cast hcast
  have hy23_dvd : y₂ * y₃ ∣ n * x₁ := by
    have hdvd : y₂ * y₃ ∣ n * x₁ * (y₂ + y₃) := ⟨(m * x₁ - n) * d, by linarith⟩
    exact (coprime_mul_add hcop_y).dvd_of_dvd_mul_right hdvd
  set k := (n * x₁) / (y₂ * y₃)
  have hk_eq : k * (y₂ * y₃) = n * x₁ := Nat.div_mul_cancel hy23_dvd
  have hk_pos : 1 ≤ k := div_pos_of_dvd_of_pos hy23_dvd (by positivity)
  have hud_eq : (m * x₁ - n) * d = k * (y₂ + y₃) := by
    have h1 : (m * x₁ - n) * d * (y₂ * y₃) = k * (y₂ + y₃) * (y₂ * y₃) := by
      rw [hu_eq, ← hk_eq]; ring
    exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < y₂ * y₃) h1
  set c := Nat.gcd d k
  have hc_pos : 1 ≤ c := Nat.gcd_pos_of_pos_left k hd_pos
  set d₁ := d / c
  set k₁ := k / c
  have hcd1 : c * d₁ = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d k)
  have hck1 : c * k₁ = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right d k)
  have hd1_pos : 1 ≤ d₁ := div_pos_of_dvd_of_pos (Nat.gcd_dvd_left d k) hd_pos
  have hk1_pos : 1 ≤ k₁ := div_pos_of_dvd_of_pos (Nat.gcd_dvd_right d k) hk_pos
  have hcop_dk : Nat.Coprime d₁ k₁ := Nat.coprime_div_gcd_div_gcd hc_pos
  have hud1_eq : (m * x₁ - n) * d₁ = k₁ * (y₂ + y₃) := by
    have h1 : c * ((m * x₁ - n) * d₁) = c * (k₁ * (y₂ + y₃)) := by
      calc c * ((m * x₁ - n) * d₁) = (m * x₁ - n) * (c * d₁) := by ring
        _ = (m * x₁ - n) * d := by rw [hcd1]
        _ = k * (y₂ + y₃) := hud_eq
        _ = (c * k₁) * (y₂ + y₃) := by rw [hck1]
        _ = c * (k₁ * (y₂ + y₃)) := by ring
    exact Nat.eq_of_mul_eq_mul_left hc_pos h1
  have hnx1 : n * x₁ = c * k₁ * y₂ * y₃ := by
    calc n * x₁ = k * (y₂ * y₃) := hk_eq.symm
      _ = (c * k₁) * (y₂ * y₃) := by rw [hck1]
      _ = c * k₁ * y₂ * y₃ := by ring
  have hk1_mul_eq : k₁ * (c * d₁ * m * y₂ * y₃) = d₁ * n ^ 2 + k₁ * (n * (y₂ + y₃)) := by
    have hsub : (m * x₁ - n) * d₁ * n + n ^ 2 * d₁ = m * (n * x₁) * d₁ := by
      have : (m * x₁ - n) + n = m * x₁ := Nat.sub_add_cancel hlt_mn.le
      have h2 : ((m * x₁ - n) + n) * d₁ * n = m * x₁ * d₁ * n := by rw [this]
      nlinarith
    have h3 : (m * x₁ - n) * d₁ * n = k₁ * (y₂ + y₃) * n := by rw [hud1_eq]
    rw [h3, hnx1] at hsub
    linarith
  have hk1_dvd : k₁ ∣ n ^ 2 := by
    have hdvd : k₁ ∣ d₁ * n ^ 2 := by
      have h1 : k₁ ∣ k₁ * (c * d₁ * m * y₂ * y₃) := dvd_mul_right _ _
      have h2 : k₁ ∣ k₁ * (n * (y₂ + y₃)) := dvd_mul_right _ _
      rw [hk1_mul_eq] at h1
      exact (Nat.dvd_add_left h2).mp h1
    exact hcop_dk.symm.dvd_of_dvd_mul_left hdvd
  set s := n ^ 2 / k₁
  have hk1s : k₁ * s = n ^ 2 := Nat.mul_div_cancel' hk1_dvd
  have hs_pos : 1 ≤ s := div_pos_of_dvd_of_pos hk1_dvd (by positivity)
  have hcore : c * d₁ * m * y₂ * y₃ = d₁ * s + n * (y₂ + y₃) := by
    have h1 : k₁ * (c * d₁ * m * y₂ * y₃) = k₁ * (d₁ * s + n * (y₂ + y₃)) := by
      rw [hk1_mul_eq, ← hk1s]; ring
    exact Nat.eq_of_mul_eq_mul_left hk1_pos h1
  set g := Nat.gcd n k₁
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left k₁ hn
  set n' := n / g
  set k₁' := k₁ / g
  have hgn' : g * n' = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k₁)
  have hgk1' : g * k₁' = k₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_right n k₁)
  have hn'_pos : 1 ≤ n' := div_pos_of_dvd_of_pos (Nat.gcd_dvd_left n k₁) hn
  have hk1'_pos : 1 ≤ k₁' := div_pos_of_dvd_of_pos (Nat.gcd_dvd_right n k₁) hk1_pos
  have hcop_nk : Nat.Coprime n' k₁' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hn'x1 : n' * x₁ = k₁' * (c * (y₂ * y₃)) := by
    have h1 : g * (n' * x₁) = g * (k₁' * (c * (y₂ * y₃))) := by
      calc g * (n' * x₁) = (g * n') * x₁ := by ring
        _ = n * x₁ := by rw [hgn']
        _ = c * k₁ * y₂ * y₃ := hnx1
        _ = c * (g * k₁') * y₂ * y₃ := by rw [hgk1']
        _ = g * (k₁' * (c * (y₂ * y₃))) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos h1
  have hn'_dvd : n' ∣ c * (y₂ * y₃) := by
    have hdvd : n' ∣ k₁' * (c * (y₂ * y₃)) := ⟨x₁, hn'x1.symm⟩
    exact hcop_nk.dvd_of_dvd_mul_left hdvd
  set ac := Nat.gcd n' c
  have hac_pos : 1 ≤ ac := Nat.gcd_pos_of_pos_left c hn'_pos
  have hac_dvd_n' : ac ∣ n' := Nat.gcd_dvd_left n' c
  have hac_dvd_c : ac ∣ c := Nat.gcd_dvd_right n' c
  set c' := c / ac
  have hacc' : ac * c' = c := Nat.mul_div_cancel' hac_dvd_c
  have hc'_pos : 1 ≤ c' := div_pos_of_dvd_of_pos hac_dvd_c hc_pos
  have hcop_ac : Nat.Coprime (n' / ac) c' := Nat.coprime_div_gcd_div_gcd hac_pos
  have hn''_dvd : n' / ac ∣ y₂ * y₃ := by
    have h1 : ac * (n' / ac) ∣ ac * (c' * (y₂ * y₃)) := by
      rw [Nat.mul_div_cancel' hac_dvd_n', ← mul_assoc, hacc']
      exact hn'_dvd
    have h2 : n' / ac ∣ c' * (y₂ * y₃) := (Nat.mul_dvd_mul_iff_left hac_pos).mp h1
    exact hcop_ac.dvd_of_dvd_mul_left h2
  set a2 := Nat.gcd (n' / ac) y₂
  have hn''_pos : 1 ≤ n' / ac := div_pos_of_dvd_of_pos hac_dvd_n' hn'_pos
  have ha2_pos : 1 ≤ a2 := Nat.gcd_pos_of_pos_left y₂ hn''_pos
  have ha2_dvd_n'' : a2 ∣ n' / ac := Nat.gcd_dvd_left (n' / ac) y₂
  have ha2_dvd_y2 : a2 ∣ y₂ := Nat.gcd_dvd_right (n' / ac) y₂
  set y₂' := y₂ / a2
  have ha2y2' : a2 * y₂' = y₂ := Nat.mul_div_cancel' ha2_dvd_y2
  have hy2'_pos : 1 ≤ y₂' := div_pos_of_dvd_of_pos ha2_dvd_y2 hy2_pos
  set a3 := (n' / ac) / a2
  have hcop_a2 : Nat.Coprime a3 y₂' := Nat.coprime_div_gcd_div_gcd ha2_pos
  have ha3_dvd_y3 : a3 ∣ y₃ := by
    have h1 : a2 * a3 ∣ a2 * (y₂' * y₃) := by
      rw [Nat.mul_div_cancel' ha2_dvd_n'', ← mul_assoc, ha2y2']
      exact hn''_dvd
    have h2 : a3 ∣ y₂' * y₃ := (Nat.mul_dvd_mul_iff_left ha2_pos).mp h1
    exact hcop_a2.dvd_of_dvd_mul_left h2
  set y₃' := y₃ / a3
  have ha3y3' : a3 * y₃' = y₃ := Nat.mul_div_cancel' ha3_dvd_y3
  have hy3'_pos : 1 ≤ y₃' := div_pos_of_dvd_of_pos ha3_dvd_y3 hy3_pos
  have ha_prod : ac * a2 * a3 = n' := by
    rw [mul_assoc, Nat.mul_div_cancel' ha2_dvd_n'', Nat.mul_div_cancel' hac_dvd_n']
  have hx1_eq : x₁ = k₁' * c' * y₂' * y₃' := by
    have h1 : n' * x₁ = n' * (k₁' * c' * y₂' * y₃') := by
      rw [hn'x1, ← ha_prod, ← hacc', ← ha2y2', ← ha3y3']
      ring
    exact Nat.eq_of_mul_eq_mul_left hn'_pos h1
  exact ⟨hlt_mn, hle_3n, hd_pos, hdy2, hdy3, hy2_pos, hy3_pos, hk_eq, hk_pos,
    hc_pos, hcd1, hck1, hd1_pos, hk1_pos, hk1_dvd, hk1s, hs_pos, hcore,
    rfl, hn'_pos, rfl, rfl, hac_dvd_n', ha2_dvd_n'', hacc', ha2y2', ha3y3',
    hc'_pos, hy2'_pos, hy3'_pos, hx1_eq, hk1'_pos⟩

def phi3OfParam (m n M : ℕ) (P : Param3) : TagKey3 :=
  if P.y₂' * P.y₃' ≤ M then
    ⟨0, ⟨P.k₁, P.ac, P.a2, P.y₂', P.y₃'⟩, P.d₁⟩
  else if P.c' * P.y₂' ≤ M then
    ⟨1, ⟨P.k₁, P.ac, P.a2, P.c', P.y₂'⟩, P.c * m * P.y₂ * P.d₁ - n⟩
  else
    ⟨2, ⟨P.k₁, P.ac, P.a2, P.c', P.y₃'⟩, P.c * m * P.y₃ * P.d₁ - n⟩

def phi3 (m n M : ℕ) (t : ℕ × ℕ × ℕ) : TagKey3 :=
  phi3OfParam m n M (extract3 n t)

lemma phi3OfParam_maps_to {m n : ℕ} {t : ℕ × ℕ × ℕ} {P : Param3}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hsol : t ∈ sols3 m n) (hp : Param3Props m n t P) :
    let M := ⌊((3 * n : ℝ) / m) ^ ((2 : ℝ) / 3)⌋₊
    phi3OfParam m n M P ∈ finset3 m n M := by
  intro M
  have hmem_base : ∀ p q, 1 ≤ p → 1 ≤ q → p * q ≤ M →
      (⟨P.k₁, P.ac, P.a2, p, q⟩ : Key3) ∈ baseKeys3 n M := by
    intro p q hp1 hq1 hpq
    simp only [baseKeys3, Finset.mem_biUnion, Finset.mem_image, Prod.exists]
    refine ⟨P.k₁, Nat.mem_divisors.mpr ⟨hp.hk1_dvd, by positivity⟩,
      P.ac, Nat.mem_divisors.mpr ⟨hp.hn'_def ▸ hp.hac_dvd, by
        rw [← hp.hn'_def]; exact Nat.ne_of_gt hp.hn'_pos⟩,
      P.a2, Nat.mem_divisors.mpr ⟨hp.hn'_def ▸ hp.ha2_dvd, by
        rw [← hp.hn'_def]; exact Nat.ne_of_gt (div_pos_of_dvd_of_pos hp.hac_dvd hp.hn'_pos)⟩,
      p, q, mem_pairsLe_of_mul_le hp1 hq1 hpq, rfl⟩
  have hmin_le : P.y₂' * P.y₃' ≤ M ∨ P.c' * P.y₂' ≤ M ∨ P.c' * P.y₃' ≤ M := by
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨h1, h2, h3⟩
    have hfloor : ∀ a : ℕ, M < a → ((3 * n : ℝ) / m) ^ ((2 : ℝ) / 3) < (a : ℝ) := by
      intro a ha
      have ha' : ⌊((3 * n : ℝ) / m) ^ ((2 : ℝ) / 3)⌋₊ + 1 ≤ a := ha
      have haR : (⌊((3 * n : ℝ) / m) ^ ((2 : ℝ) / 3)⌋₊ : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast ha'
      exact lt_of_lt_of_le (Nat.lt_floor_add_one _) haR
    have hr1 := hfloor _ h1
    have hr2 := hfloor _ h2
    have hr3 := hfloor _ h3
    have hprod_lt : (((3 * n : ℝ) / m) ^ ((2 : ℝ) / 3)) ^ 3 <
        ((P.y₂' * P.y₃' : ℕ) : ℝ) * ((P.c' * P.y₂' : ℕ) : ℝ) * ((P.c' * P.y₃' : ℕ) : ℝ) := by
      have hnn : 0 ≤ ((3 * n : ℝ) / m) ^ ((2 : ℝ) / 3) := by positivity
      have h12 : (((3 * n : ℝ) / m) ^ ((2 : ℝ) / 3)) * (((3 * n : ℝ) / m) ^ ((2 : ℝ) / 3)) <
          ((P.y₂' * P.y₃' : ℕ) : ℝ) * ((P.c' * P.y₂' : ℕ) : ℝ) :=
        mul_lt_mul'' hr1 hr2 hnn hnn
      have h123 := mul_lt_mul'' h12 hr3 (mul_nonneg hnn hnn) hnn
      linarith [show (((3 * n : ℝ) / m) ^ ((2 : ℝ) / 3)) ^ 3 =
        (((3 * n : ℝ) / m) ^ ((2 : ℝ) / 3)) * (((3 * n : ℝ) / m) ^ ((2 : ℝ) / 3)) *
        (((3 * n : ℝ) / m) ^ ((2 : ℝ) / 3)) by ring]
    have hlhs : (((3 * n : ℝ) / m) ^ ((2 : ℝ) / 3)) ^ 3 = ((3 * n : ℝ) / m) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hprod_le : P.c' * P.y₂' * P.y₃' ≤ t.1 := by
      have h1 := hp.hx1_eq
      have h2 := hp.hk1'_pos
      calc P.c' * P.y₂' * P.y₃' = 1 * P.c' * P.y₂' * P.y₃' := by ring
        _ ≤ P.k₁' * P.c' * P.y₂' * P.y₃' := by gcongr
        _ = t.1 := h1.symm
    have hprod_le_real : ((P.c' * P.y₂' * P.y₃' : ℕ) : ℝ) ≤ (3 * n : ℝ) / m := by
      rw [le_div_iff₀ (by exact_mod_cast hm)]
      have hle3 := hp.hle_3n
      have : (P.c' * P.y₂' * P.y₃') * m ≤ 3 * n := by nlinarith
      exact_mod_cast this
    have hrhs_le : ((P.y₂' * P.y₃' : ℕ) : ℝ) * ((P.c' * P.y₂' : ℕ) : ℝ) * ((P.c' * P.y₃' : ℕ) : ℝ) ≤
        ((3 * n : ℝ) / m) ^ 2 := by
      have heqR : ((P.y₂' * P.y₃' : ℕ) : ℝ) * ((P.c' * P.y₂' : ℕ) : ℝ) * ((P.c' * P.y₃' : ℕ) : ℝ) =
          ((P.c' * P.y₂' * P.y₃' : ℕ) : ℝ) ^ 2 := by
        push_cast; ring
      rw [heqR]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hprod_le_real 2
    linarith
  have hcore_int : (P.c : ℤ) * P.d₁ * m * P.y₂ * P.y₃ = (P.d₁ : ℤ) * P.s + n * (P.y₂ + P.y₃) := by
    exact_mod_cast hp.hcore
  unfold phi3OfParam
  split_ifs with hA hB
  · -- Case A
    rw [finset3, Finset.mem_biUnion]
    refine ⟨⟨P.k₁, P.ac, P.a2, P.y₂', P.y₃'⟩, hmem_base P.y₂' P.y₃' hp.hy2'_pos hp.hy3'_pos hA, ?_⟩
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    rw [Finset.mem_image]
    refine ⟨P.d₁, Nat.mem_divisors.mpr ⟨?_, ?_⟩, rfl⟩
    · change P.d₁ ∣ n * (P.a2 * P.y₂' + ((n / Nat.gcd n P.k₁) / P.ac) / P.a2 * P.y₃')
      rw [← hp.hn'_def, ← hp.ha3_def, hp.ha2y2', hp.ha3y3']
      have h1 : P.d₁ ∣ P.c * P.d₁ * m * P.y₂ * P.y₃ := ⟨P.c * m * P.y₂ * P.y₃, by ring⟩
      have h2 : P.d₁ ∣ P.d₁ * P.s := dvd_mul_right P.d₁ P.s
      rw [hp.hcore] at h1
      exact (Nat.dvd_add_right h2).mp h1
    · change n * (P.a2 * P.y₂' + ((n / Nat.gcd n P.k₁) / P.ac) / P.a2 * P.y₃') ≠ 0
      rw [← hp.hn'_def, ← hp.ha3_def, hp.ha2y2', hp.ha3y3']
      have := hp.hy2_pos; have := hp.hy3_pos; positivity
  · -- Case B
    rw [finset3, Finset.mem_biUnion]
    refine ⟨⟨P.k₁, P.ac, P.a2, P.c', P.y₂'⟩, hmem_base P.c' P.y₂' hp.hc'_pos hp.hy2'_pos hB, ?_⟩
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    rw [Finset.mem_image]
    refine ⟨P.c * m * P.y₂ * P.d₁ - n, Nat.mem_divisors.mpr ⟨?_, ?_⟩, rfl⟩
    · change P.c * m * P.y₂ * P.d₁ - n ∣ n * ((P.ac * P.c') * m * (P.a2 * P.y₂') ^ 2 + n ^ 2 / P.k₁)
      rw [← hp.hs_def, hp.hacc', hp.ha2y2']
      have hgt1 : n < P.c * m * P.y₂ * P.d₁ := by
        have hx2_eq : P.c * P.d₁ * P.y₂ = t.2.1 := by rw [hp.hcd1, hp.hdy2]
        have : P.c * m * P.y₂ * P.d₁ = m * t.2.1 := by rw [← hx2_eq]; ring
        have hx12 : t.1 ≤ t.2.1 := hsol.2.1
        have := hp.hlt_mn
        nlinarith
      have hgt2 : P.s < P.c * m * P.y₂ * P.y₃ := by
        have : P.d₁ * P.s < P.d₁ * (P.c * m * P.y₂ * P.y₃) := by
          have : P.d₁ * (P.c * m * P.y₂ * P.y₃) = P.c * P.d₁ * m * P.y₂ * P.y₃ := by ring
          rw [this, hp.hcore]
          have := hp.hy2_pos; have := hp.hy3_pos
          have : 0 < n * (P.y₂ + P.y₃) := by positivity
          omega
        exact Nat.lt_of_mul_lt_mul_left this
      have hmul_int : ((P.c * m * P.y₂ * P.d₁ - n : ℕ) : ℤ) * ((P.c * m * P.y₂ * P.y₃ - P.s : ℕ) : ℤ) =
          ((n * (P.c * m * P.y₂ ^ 2 + P.s) : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub hgt1.le, Nat.cast_sub hgt2.le]
        linear_combination (P.c * m * P.y₂ : ℤ) * hcore_int
      have hmul_nat : (P.c * m * P.y₂ * P.d₁ - n) * (P.c * m * P.y₂ * P.y₃ - P.s) =
          n * (P.c * m * P.y₂ ^ 2 + P.s) := by
        exact_mod_cast hmul_int
      exact ⟨P.c * m * P.y₂ * P.y₃ - P.s, hmul_nat.symm⟩
    · change n * ((P.ac * P.c') * m * (P.a2 * P.y₂') ^ 2 + n ^ 2 / P.k₁) ≠ 0
      rw [← hp.hs_def, hp.hacc', hp.ha2y2']
      have := hp.hs_pos; positivity
  · -- Case C
    have hC : P.c' * P.y₃' ≤ M := by tauto
    rw [finset3, Finset.mem_biUnion]
    refine ⟨⟨P.k₁, P.ac, P.a2, P.c', P.y₃'⟩, hmem_base P.c' P.y₃' hp.hc'_pos hp.hy3'_pos hC, ?_⟩
    apply Finset.mem_union_right
    rw [Finset.mem_image]
    refine ⟨P.c * m * P.y₃ * P.d₁ - n, Nat.mem_divisors.mpr ⟨?_, ?_⟩, rfl⟩
    · change P.c * m * P.y₃ * P.d₁ - n ∣
        n * ((P.ac * P.c') * m * (((n / Nat.gcd n P.k₁) / P.ac) / P.a2 * P.y₃') ^ 2 + n ^ 2 / P.k₁)
      rw [← hp.hn'_def, ← hp.ha3_def, ← hp.hs_def, hp.hacc', hp.ha3y3']
      have hgt1 : n < P.c * m * P.y₃ * P.d₁ := by
        have hx3_eq : P.c * P.d₁ * P.y₃ = t.2.2 := by rw [hp.hcd1, hp.hdy3]
        have : P.c * m * P.y₃ * P.d₁ = m * t.2.2 := by rw [← hx3_eq]; ring
        have hx13 : t.1 ≤ t.2.2 := le_trans hsol.2.1 hsol.2.2.1
        have := hp.hlt_mn
        nlinarith
      have hgt2 : P.s < P.c * m * P.y₃ * P.y₂ := by
        have : P.d₁ * P.s < P.d₁ * (P.c * m * P.y₃ * P.y₂) := by
          have : P.d₁ * (P.c * m * P.y₃ * P.y₂) = P.c * P.d₁ * m * P.y₂ * P.y₃ := by ring
          rw [this, hp.hcore]
          have := hp.hy2_pos; have := hp.hy3_pos
          have : 0 < n * (P.y₂ + P.y₃) := by positivity
          omega
        exact Nat.lt_of_mul_lt_mul_left this
      have hmul_int : ((P.c * m * P.y₃ * P.d₁ - n : ℕ) : ℤ) * ((P.c * m * P.y₃ * P.y₂ - P.s : ℕ) : ℤ) =
          ((n * (P.c * m * P.y₃ ^ 2 + P.s) : ℕ) : ℤ) := by
        push_cast [Nat.cast_sub hgt1.le, Nat.cast_sub hgt2.le]
        linear_combination (P.c * m * P.y₃ : ℤ) * hcore_int
      have hmul_nat : (P.c * m * P.y₃ * P.d₁ - n) * (P.c * m * P.y₃ * P.y₂ - P.s) =
          n * (P.c * m * P.y₃ ^ 2 + P.s) := by
        exact_mod_cast hmul_int
      exact ⟨P.c * m * P.y₃ * P.y₂ - P.s, hmul_nat.symm⟩
    · change n * ((P.ac * P.c') * m * (((n / Nat.gcd n P.k₁) / P.ac) / P.a2 * P.y₃') ^ 2 + n ^ 2 / P.k₁) ≠ 0
      rw [← hp.hn'_def, ← hp.ha3_def, ← hp.hs_def, hp.hacc', hp.ha3y3']
      have := hp.hs_pos; positivity

lemma phi3_maps_to (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    let M := ⌊((3 * n : ℝ) / m) ^ ((2 : ℝ) / 3)⌋₊
    ∀ t ∈ sols3 m n, phi3 m n M t ∈ finset3 m n M := by
  intro M t hsol
  exact phi3OfParam_maps_to hm hn hsol (extract3_props hn hsol)

lemma phi3OfParam_inj {m n M : ℕ} {t t' : ℕ × ℕ × ℕ} {P Q : Param3}
    (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hsol : t ∈ sols3 m n) (hsol' : t' ∈ sols3 m n)
    (hp : Param3Props m n t P) (hq : Param3Props m n t' Q)
    (hphi : phi3OfParam m n M P = phi3OfParam m n M Q) : t = t' := by
  have hreconstruct : P.k₁ = Q.k₁ → P.c = Q.c → P.d₁ = Q.d₁ → P.y₂ = Q.y₂ → P.y₃ = Q.y₃ →
      t = t' := by
    intro ek1 ec ed1 ey2 ey3
    have ek : P.k = Q.k := by rw [← hp.hck1, ← hq.hck1, ec, ek1]
    have ed : P.d = Q.d := by rw [← hp.hcd1, ← hq.hcd1, ec, ed1]
    have ex2 : t.2.1 = t'.2.1 := by rw [← hp.hdy2, ← hq.hdy2, ed, ey2]
    have ex3 : t.2.2 = t'.2.2 := by rw [← hp.hdy3, ← hq.hdy3, ed, ey3]
    have ex1 : t.1 = t'.1 := by
      have h1 : n * t.1 = n * t'.1 := by rw [← hp.hk_eq, ← hq.hk_eq, ek, ey2, ey3]
      exact Nat.eq_of_mul_eq_mul_left hn h1
    exact Prod.ext ex1 (Prod.ext ex2 ex3)
  unfold phi3OfParam at hphi
  split_ifs at hphi with hA hA' hB' hB hB'' hC'
  · -- Both Case A
    have htag := congr_arg TagKey3.key hphi
    have ed1 : P.d₁ = Q.d₁ := congr_arg TagKey3.D hphi
    have ek1 : P.k₁ = Q.k₁ := congr_arg Key3.k₁ htag
    have eac : P.ac = Q.ac := congr_arg Key3.ac htag
    have ea2 : P.a2 = Q.a2 := congr_arg Key3.a2 htag
    have ey2' : P.y₂' = Q.y₂' := congr_arg Key3.p htag
    have ey3' : P.y₃' = Q.y₃' := congr_arg Key3.q htag
    have en' : P.n' = Q.n' := by rw [hp.hn'_def, hq.hn'_def, ek1]
    have ea3 : P.a3 = Q.a3 := by rw [hp.ha3_def, hq.ha3_def, en', eac, ea2]
    have es : P.s = Q.s := by rw [hp.hs_def, hq.hs_def, ek1]
    have ey2 : P.y₂ = Q.y₂ := by rw [← hp.ha2y2', ← hq.ha2y2', ea2, ey2']
    have ey3 : P.y₃ = Q.y₃ := by rw [← hp.ha3y3', ← hq.ha3y3', ea3, ey3']
    have ec : P.c = Q.c := by
      have h1 : P.c * (P.d₁ * m * P.y₂ * P.y₃) = Q.c * (P.d₁ * m * P.y₂ * P.y₃) := by
        calc P.c * (P.d₁ * m * P.y₂ * P.y₃) = P.c * P.d₁ * m * P.y₂ * P.y₃ := by ring
          _ = P.d₁ * P.s + n * (P.y₂ + P.y₃) := hp.hcore
          _ = Q.d₁ * Q.s + n * (Q.y₂ + Q.y₃) := by rw [ed1, es, ey2, ey3]
          _ = Q.c * Q.d₁ * m * Q.y₂ * Q.y₃ := hq.hcore.symm
          _ = Q.c * (P.d₁ * m * P.y₂ * P.y₃) := by rw [← ed1, ← ey2, ← ey3]; ring
      have := hp.hd1_pos; have := hp.hy2_pos; have := hp.hy3_pos
      exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < P.d₁ * m * P.y₂ * P.y₃) h1
    exact hreconstruct ek1 ec ed1 ey2 ey3
  · have h := congr_arg TagKey3.tag hphi; simp only at h; omega
  · have h := congr_arg TagKey3.tag hphi; simp only at h; omega
  · have h := congr_arg TagKey3.tag hphi; simp only at h; omega
  · -- Both Case B
    have htag := congr_arg TagKey3.key hphi
    have eD : P.c * m * P.y₂ * P.d₁ - n = Q.c * m * Q.y₂ * Q.d₁ - n := congr_arg TagKey3.D hphi
    have ek1 : P.k₁ = Q.k₁ := congr_arg Key3.k₁ htag
    have eac : P.ac = Q.ac := congr_arg Key3.ac htag
    have ea2 : P.a2 = Q.a2 := congr_arg Key3.a2 htag
    have ec' : P.c' = Q.c' := congr_arg Key3.p htag
    have ey2' : P.y₂' = Q.y₂' := congr_arg Key3.q htag
    have es : P.s = Q.s := by rw [hp.hs_def, hq.hs_def, ek1]
    have ec : P.c = Q.c := by rw [← hp.hacc', ← hq.hacc', eac, ec']
    have ey2 : P.y₂ = Q.y₂ := by rw [← hp.ha2y2', ← hq.ha2y2', ea2, ey2']
    have hgt1 : n < P.c * m * P.y₂ * P.d₁ := by
      have hx2_eq : P.c * m * P.y₂ * P.d₁ = m * t.2.1 := by
        calc P.c * m * P.y₂ * P.d₁ = m * ((P.c * P.d₁) * P.y₂) := by ring
          _ = m * (P.d * P.y₂) := by rw [hp.hcd1]
          _ = m * t.2.1 := by rw [hp.hdy2]
      rw [hx2_eq]
      exact lt_of_lt_of_le hp.hlt_mn (Nat.mul_le_mul_left m hsol.2.1)
    have hgt1' : n < Q.c * m * Q.y₂ * Q.d₁ := by
      have hx2_eq' : Q.c * m * Q.y₂ * Q.d₁ = m * t'.2.1 := by
        calc Q.c * m * Q.y₂ * Q.d₁ = m * ((Q.c * Q.d₁) * Q.y₂) := by ring
          _ = m * (Q.d * Q.y₂) := by rw [hq.hcd1]
          _ = m * t'.2.1 := by rw [hq.hdy2]
      rw [hx2_eq']
      exact lt_of_lt_of_le hq.hlt_mn (Nat.mul_le_mul_left m hsol'.2.1)
    have ed1 : P.d₁ = Q.d₁ := by
      have h1 : P.c * m * P.y₂ * P.d₁ = P.c * m * P.y₂ * Q.d₁ := by
        have hadd := congr_arg (· + n) eD
        rw [Nat.sub_add_cancel hgt1.le, Nat.sub_add_cancel hgt1'.le, ← ec, ← ey2] at hadd
        exact hadd
      have := hp.hc_pos; have := hp.hy2_pos
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < P.c * m * P.y₂) h1
    have ey3 : P.y₃ = Q.y₃ := by
      have hL : (P.c * m * P.y₂ * P.d₁ - n) * P.y₃ = P.d₁ * P.s + n * P.y₂ := by
        have h1 : (P.c * m * P.y₂ * P.d₁ - n) * P.y₃ + n * P.y₃ = P.c * (P.d₁ * m * P.y₂ * P.y₃) := by
          have : (P.c * m * P.y₂ * P.d₁ - n) + n = P.c * m * P.y₂ * P.d₁ := Nat.sub_add_cancel hgt1.le
          calc (P.c * m * P.y₂ * P.d₁ - n) * P.y₃ + n * P.y₃
              = ((P.c * m * P.y₂ * P.d₁ - n) + n) * P.y₃ := by ring
            _ = P.c * m * P.y₂ * P.d₁ * P.y₃ := by rw [this]
            _ = P.c * (P.d₁ * m * P.y₂ * P.y₃) := by ring
        have hcore' : P.c * (P.d₁ * m * P.y₂ * P.y₃) = P.d₁ * P.s + n * P.y₂ + n * P.y₃ := by
          calc P.c * (P.d₁ * m * P.y₂ * P.y₃) = P.c * P.d₁ * m * P.y₂ * P.y₃ := by ring
            _ = P.d₁ * P.s + n * (P.y₂ + P.y₃) := hp.hcore
            _ = P.d₁ * P.s + n * P.y₂ + n * P.y₃ := by ring
        omega
      have hR : (Q.c * m * Q.y₂ * Q.d₁ - n) * Q.y₃ = Q.d₁ * Q.s + n * Q.y₂ := by
        have h1 : (Q.c * m * Q.y₂ * Q.d₁ - n) * Q.y₃ + n * Q.y₃ = Q.c * (Q.d₁ * m * Q.y₂ * Q.y₃) := by
          have : (Q.c * m * Q.y₂ * Q.d₁ - n) + n = Q.c * m * Q.y₂ * Q.d₁ := Nat.sub_add_cancel hgt1'.le
          calc (Q.c * m * Q.y₂ * Q.d₁ - n) * Q.y₃ + n * Q.y₃
              = ((Q.c * m * Q.y₂ * Q.d₁ - n) + n) * Q.y₃ := by ring
            _ = Q.c * m * Q.y₂ * Q.d₁ * Q.y₃ := by rw [this]
            _ = Q.c * (Q.d₁ * m * Q.y₂ * Q.y₃) := by ring
        have hcore' : Q.c * (Q.d₁ * m * Q.y₂ * Q.y₃) = Q.d₁ * Q.s + n * Q.y₂ + n * Q.y₃ := by
          calc Q.c * (Q.d₁ * m * Q.y₂ * Q.y₃) = Q.c * Q.d₁ * m * Q.y₂ * Q.y₃ := by ring
            _ = Q.d₁ * Q.s + n * (Q.y₂ + Q.y₃) := hq.hcore
            _ = Q.d₁ * Q.s + n * Q.y₂ + n * Q.y₃ := by ring
        omega
      have h1 : (P.c * m * P.y₂ * P.d₁ - n) * P.y₃ = (P.c * m * P.y₂ * P.d₁ - n) * Q.y₃ := by
        rw [hL, ed1, es, ey2, ← hR, ec]
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < P.c * m * P.y₂ * P.d₁ - n) h1
    exact hreconstruct ek1 ec ed1 ey2 ey3
  · have h := congr_arg TagKey3.tag hphi; simp only at h; omega
  · have h := congr_arg TagKey3.tag hphi; simp only at h; omega
  · have h := congr_arg TagKey3.tag hphi; simp only at h; omega
  · -- Both Case C
    have htag := congr_arg TagKey3.key hphi
    have eD : P.c * m * P.y₃ * P.d₁ - n = Q.c * m * Q.y₃ * Q.d₁ - n := congr_arg TagKey3.D hphi
    have ek1 : P.k₁ = Q.k₁ := congr_arg Key3.k₁ htag
    have eac : P.ac = Q.ac := congr_arg Key3.ac htag
    have ea2 : P.a2 = Q.a2 := congr_arg Key3.a2 htag
    have ec' : P.c' = Q.c' := congr_arg Key3.p htag
    have ey3' : P.y₃' = Q.y₃' := congr_arg Key3.q htag
    have en' : P.n' = Q.n' := by rw [hp.hn'_def, hq.hn'_def, ek1]
    have ea3 : P.a3 = Q.a3 := by rw [hp.ha3_def, hq.ha3_def, en', eac, ea2]
    have es : P.s = Q.s := by rw [hp.hs_def, hq.hs_def, ek1]
    have ec : P.c = Q.c := by rw [← hp.hacc', ← hq.hacc', eac, ec']
    have ey3 : P.y₃ = Q.y₃ := by rw [← hp.ha3y3', ← hq.ha3y3', ea3, ey3']
    have hgt1 : n < P.c * m * P.y₃ * P.d₁ := by
      have hx3_eq : P.c * m * P.y₃ * P.d₁ = m * t.2.2 := by
        calc P.c * m * P.y₃ * P.d₁ = m * ((P.c * P.d₁) * P.y₃) := by ring
          _ = m * (P.d * P.y₃) := by rw [hp.hcd1]
          _ = m * t.2.2 := by rw [hp.hdy3]
      rw [hx3_eq]
      exact lt_of_lt_of_le hp.hlt_mn (Nat.mul_le_mul_left m (le_trans hsol.2.1 hsol.2.2.1))
    have hgt1' : n < Q.c * m * Q.y₃ * Q.d₁ := by
      have hx3_eq' : Q.c * m * Q.y₃ * Q.d₁ = m * t'.2.2 := by
        calc Q.c * m * Q.y₃ * Q.d₁ = m * ((Q.c * Q.d₁) * Q.y₃) := by ring
          _ = m * (Q.d * Q.y₃) := by rw [hq.hcd1]
          _ = m * t'.2.2 := by rw [hq.hdy3]
      rw [hx3_eq']
      exact lt_of_lt_of_le hq.hlt_mn (Nat.mul_le_mul_left m (le_trans hsol'.2.1 hsol'.2.2.1))
    have ed1 : P.d₁ = Q.d₁ := by
      have h1 : P.c * m * P.y₃ * P.d₁ = P.c * m * P.y₃ * Q.d₁ := by
        have hadd := congr_arg (· + n) eD
        rw [Nat.sub_add_cancel hgt1.le, Nat.sub_add_cancel hgt1'.le, ← ec, ← ey3] at hadd
        exact hadd
      have := hp.hc_pos; have := hp.hy3_pos
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < P.c * m * P.y₃) h1
    have ey2 : P.y₂ = Q.y₂ := by
      have hL : (P.c * m * P.y₃ * P.d₁ - n) * P.y₂ = P.d₁ * P.s + n * P.y₃ := by
        have h1 : (P.c * m * P.y₃ * P.d₁ - n) * P.y₂ + n * P.y₂ = P.c * (P.d₁ * m * P.y₂ * P.y₃) := by
          have : (P.c * m * P.y₃ * P.d₁ - n) + n = P.c * m * P.y₃ * P.d₁ := Nat.sub_add_cancel hgt1.le
          calc (P.c * m * P.y₃ * P.d₁ - n) * P.y₂ + n * P.y₂
              = ((P.c * m * P.y₃ * P.d₁ - n) + n) * P.y₂ := by ring
            _ = P.c * m * P.y₃ * P.d₁ * P.y₂ := by rw [this]
            _ = P.c * (P.d₁ * m * P.y₂ * P.y₃) := by ring
        have hcore' : P.c * (P.d₁ * m * P.y₂ * P.y₃) = P.d₁ * P.s + n * P.y₂ + n * P.y₃ := by
          calc P.c * (P.d₁ * m * P.y₂ * P.y₃) = P.c * P.d₁ * m * P.y₂ * P.y₃ := by ring
            _ = P.d₁ * P.s + n * (P.y₂ + P.y₃) := hp.hcore
            _ = P.d₁ * P.s + n * P.y₂ + n * P.y₃ := by ring
        omega
      have hR : (Q.c * m * Q.y₃ * Q.d₁ - n) * Q.y₂ = Q.d₁ * Q.s + n * Q.y₃ := by
        have h1 : (Q.c * m * Q.y₃ * Q.d₁ - n) * Q.y₂ + n * Q.y₂ = Q.c * (Q.d₁ * m * Q.y₂ * Q.y₃) := by
          have : (Q.c * m * Q.y₃ * Q.d₁ - n) + n = Q.c * m * Q.y₃ * Q.d₁ := Nat.sub_add_cancel hgt1'.le
          calc (Q.c * m * Q.y₃ * Q.d₁ - n) * Q.y₂ + n * Q.y₂
              = ((Q.c * m * Q.y₃ * Q.d₁ - n) + n) * Q.y₂ := by ring
            _ = Q.c * m * Q.y₃ * Q.d₁ * Q.y₂ := by rw [this]
            _ = Q.c * (Q.d₁ * m * Q.y₂ * Q.y₃) := by ring
        have hcore' : Q.c * (Q.d₁ * m * Q.y₂ * Q.y₃) = Q.d₁ * Q.s + n * Q.y₂ + n * Q.y₃ := by
          calc Q.c * (Q.d₁ * m * Q.y₂ * Q.y₃) = Q.c * Q.d₁ * m * Q.y₂ * Q.y₃ := by ring
            _ = Q.d₁ * Q.s + n * (Q.y₂ + Q.y₃) := hq.hcore
            _ = Q.d₁ * Q.s + n * Q.y₂ + n * Q.y₃ := by ring
        omega
      have h1 : (P.c * m * P.y₃ * P.d₁ - n) * P.y₂ = (P.c * m * P.y₃ * P.d₁ - n) * Q.y₂ := by
        rw [hL, ed1, es, ey3, ← hR, ec]
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < P.c * m * P.y₃ * P.d₁ - n) h1
    exact hreconstruct ek1 ec ed1 ey2 ey3

lemma phi3_injOn (m n M : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Set.InjOn (phi3 m n M) (sols3 m n) := by
  intro t hsol t' hsol' hphi
  exact phi3OfParam_inj hm hn hsol hsol' (extract3_props hn hsol) (extract3_props hn hsol') hphi

lemma sols3_bound (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n)
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 < C)
    (hdiv : ∀ N : ℕ, 0 < N → (N.divisors.card : ℝ) ≤ C * (N : ℝ) ^ δ) :
    (sols3 m n).Finite ∧
      ((sols3 m n).ncard : ℝ) ≤
        3 * C ^ 5 * (82 : ℝ) ^ δ * (3 : ℝ) ^ ((2 : ℝ) / 3 + δ) *
          ((n : ℝ) / m) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ (13 * δ) := by
  by_cases hmn : m ≤ 3 * n
  · set M := ⌊((3 * n : ℝ) / m) ^ ((2 : ℝ) / 3)⌋₊
    have hM_le_real : (M : ℝ) ≤ ((3 * n : ℝ) / m) ^ ((2 : ℝ) / 3) :=
      Nat.floor_le (by positivity)
    have h3nm_ge1 : (1 : ℝ) ≤ (3 * n : ℝ) / m := by
      rw [one_le_div (by exact_mod_cast hm)]
      exact_mod_cast hmn
    have h3nm_le : (3 * n : ℝ) / m ≤ (3 * n : ℝ) := by
      exact div_le_self (by positivity) (by exact_mod_cast hm)
    have hM_le_3n_real : (M : ℝ) ≤ 3 * n := by
      calc (M : ℝ) ≤ ((3 * n : ℝ) / m) ^ ((2 : ℝ) / 3) := hM_le_real
        _ ≤ ((3 * n : ℝ) / m) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h3nm_ge1 (by norm_num)
        _ = (3 * n : ℝ) / m := Real.rpow_one _
        _ ≤ 3 * n := h3nm_le
    have hM_le_3n : M ≤ 3 * n := by exact_mod_cast hM_le_3n_real
    have hfin_card := finite_and_ncard_le_of_injOn (phi3_maps_to m n hm hn) (phi3_injOn m n M hm hn)
    refine ⟨hfin_card.1, ?_⟩
    have hcard_f3 := card_finset3_le m n M hm hn hmn hM_le_3n hδ hC hdiv
    have hM_rpow : (M : ℝ) ^ δ ≤ (3 : ℝ) ^ δ * (n : ℝ) ^ δ := by
      calc (M : ℝ) ^ δ ≤ (3 * (n : ℝ)) ^ δ :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hM_le_3n_real hδ.le
        _ = (3 : ℝ) ^ δ * (n : ℝ) ^ δ := Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)
    have hM_split : ((3 * n : ℝ) / m) ^ ((2 : ℝ) / 3) =
        (3 : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) / m) ^ ((2 : ℝ) / 3) := by
      rw [mul_div_assoc, Real.mul_rpow (by norm_num) (by positivity)]
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have h3_comb : (3 : ℝ) ^ ((2 : ℝ) / 3) * (3 : ℝ) ^ δ = (3 : ℝ) ^ ((2 : ℝ) / 3 + δ) := by
      rw [← Real.rpow_add (by norm_num)]
    have hn_comb : (n : ℝ) ^ (12 * δ) * (n : ℝ) ^ δ = (n : ℝ) ^ (13 * δ) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    calc ((sols3 m n).ncard : ℝ)
        ≤ ((finset3 m n M).card : ℝ) := Nat.cast_le.mpr hfin_card.2
      _ ≤ 3 * C ^ 5 * (82 : ℝ) ^ δ * (n : ℝ) ^ (12 * δ) * (M : ℝ) * (M : ℝ) ^ δ := hcard_f3
      _ ≤ 3 * C ^ 5 * (82 : ℝ) ^ δ * (n : ℝ) ^ (12 * δ) *
            ((3 : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) / m) ^ ((2 : ℝ) / 3)) *
            ((3 : ℝ) ^ δ * (n : ℝ) ^ δ) := by
          rw [← hM_split]
          gcongr
      _ = 3 * C ^ 5 * (82 : ℝ) ^ δ * ((3 : ℝ) ^ ((2 : ℝ) / 3) * (3 : ℝ) ^ δ) *
            ((n : ℝ) / m) ^ ((2 : ℝ) / 3) * ((n : ℝ) ^ (12 * δ) * (n : ℝ) ^ δ) := by ring
      _ = 3 * C ^ 5 * (82 : ℝ) ^ δ * (3 : ℝ) ^ ((2 : ℝ) / 3 + δ) *
            ((n : ℝ) / m) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ (13 * δ) := by
          rw [h3_comb, hn_comb]
  · have hempty : sols3 m n = ∅ := by
      ext ⟨x₁, x₂, x₃⟩
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hsol
      have h1 := (extract3_props hn hsol).hle_3n
      have hx1 : 1 ≤ x₁ := hsol.1
      nlinarith
    rw [hempty]
    refine ⟨Set.finite_empty, ?_⟩
    simp only [Set.ncard_empty, Nat.cast_zero]
    positivity

/- Section 5: Counting 4-term Egyptian fractions -/

lemma sum_rpow_neg_two_thirds_le (J : ℕ) :
    ∑ j ∈ Finset.range J, ((j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 3) ≤ 3 * (J : ℝ) ^ ((1 : ℝ) / 3) := by
  induction J with
  | zero =>
    simp
  | succ J ih =>
    rw [Finset.sum_range_succ]
    have hstep : ((J + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 3) ≤
        3 * ((J + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) - 3 * (J : ℝ) ^ ((1 : ℝ) / 3) := by
      have hJ1_pos : (0 : ℝ) < ((J + 1 : ℕ) : ℝ) := by positivity
      have hmul_pos : (0 : ℝ) < ((J + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by positivity
      rw [← mul_le_mul_iff_right₀ hmul_pos]
      have hlhs : ((J + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * ((J + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 3) = 1 := by
        rw [← Real.rpow_add hJ1_pos]
        norm_num
      have hrhs1 : ((J + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * ((J + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) =
          ((J + 1 : ℕ) : ℝ) := by
        rw [← Real.rpow_add hJ1_pos]
        norm_num
      have hrhs : ((J + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) *
          (3 * ((J + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) - 3 * (J : ℝ) ^ ((1 : ℝ) / 3)) =
          3 * ((J + 1 : ℕ) : ℝ) - 3 * (J : ℝ) ^ ((1 : ℝ) / 3) * ((J + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [mul_sub]
        have h1 : ((J + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * (3 * ((J + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) =
            3 * ((J + 1 : ℕ) : ℝ) := by
          calc ((J + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * (3 * ((J + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3))
              = 3 * (((J + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * ((J + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) := by ring
            _ = 3 * ((J + 1 : ℕ) : ℝ) := by rw [hrhs1]
        rw [h1]; ring
      rw [hlhs, hrhs]
      have hcube : (3 * (J : ℝ) ^ ((1 : ℝ) / 3) * ((J + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 ≤
          (3 * (J : ℝ) + 2) ^ 3 := by
        have hA : ((J : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = (J : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
          norm_num
        have hB : (((J + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = ((J + 1 : ℕ) : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
          norm_num
        have hL : (3 * (J : ℝ) ^ ((1 : ℝ) / 3) * ((J + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 =
            27 * (J : ℝ) * ((J + 1 : ℕ) : ℝ) ^ 2 := by
          rw [mul_pow, mul_pow, hA, hB]; ring
        rw [hL]
        push_cast
        have hJ_nn : (0 : ℝ) ≤ (J : ℝ) := Nat.cast_nonneg J
        nlinarith [sq_nonneg ((J : ℝ) + 1)]
      have hlin : 3 * (J : ℝ) ^ ((1 : ℝ) / 3) * ((J + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) ≤
          3 * (J : ℝ) + 2 :=
        le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hcube
      push_cast at hlin ⊢
      linarith
    linarith

lemma finite_and_ncard_le_sum_of_subset_biUnion {α ι : Type*} [DecidableEq ι]
    {s : Set α} {F : Finset ι} {g : ι → Set α}
    (hsub : s ⊆ ⋃ i ∈ F, g i) (hfin : ∀ i ∈ F, (g i).Finite) :
    s.Finite ∧ s.ncard ≤ ∑ i ∈ F, (g i).ncard := by
  have haux : (⋃ i ∈ F, g i).Finite ∧ (⋃ i ∈ F, g i).ncard ≤ ∑ i ∈ F, (g i).ncard := by
    clear hsub
    induction F using Finset.induction_on with
    | empty =>
      simp
    | @insert a F ha ih =>
      have hfin_a : (g a).Finite := hfin a (Finset.mem_insert_self a F)
      have hfin_F : ∀ i ∈ F, (g i).Finite := fun i hi => hfin i (Finset.mem_insert_of_mem hi)
      obtain ⟨hfin_U, hcard_U⟩ := ih hfin_F
      have hunion : (⋃ i ∈ insert a F, g i) = g a ∪ ⋃ i ∈ F, g i := by
        ext x; simp
      rw [hunion, Finset.sum_insert ha]
      refine ⟨hfin_a.union hfin_U, ?_⟩
      exact le_trans (Set.ncard_union_le (g a) (⋃ i ∈ F, g i)) (Nat.add_le_add_left hcard_U _)
  refine ⟨haux.1.subset hsub, ?_⟩
  exact le_trans (Set.ncard_le_ncard hsub haux.1) haux.2

def sols4 (m n : ℕ) : Set (ℕ × ℕ × ℕ × ℕ) :=
  {t | 1 ≤ t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2 ∧
    (1 : ℚ) / t.1 + 1 / t.2.1 + 1 / t.2.2.1 + 1 / t.2.2.2 = (m : ℚ) / n}

lemma sols4_exists_bound :
    ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      (sols4 m n).Finite ∧ ((sols4 m n).ncard : ℝ) ≤ C₄ * (n : ℝ) ^ ((11 : ℝ) / 6) := by
  obtain ⟨Cdiv, hCdiv_pos, hdiv⟩ := divisor_bound ((1 : ℝ) / 156) (by norm_num)
  set C₃ : ℝ := 3 * Cdiv ^ 5 * (82 : ℝ) ^ ((1 : ℝ) / 156) *
      (3 : ℝ) ^ ((2 : ℝ) / 3 + (1 : ℝ) / 156)
  have hC₃_pos : 0 < C₃ := by positivity
  have hf3 : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
      (sols3 a b).Finite ∧
        ((sols3 a b).ncard : ℝ) ≤ C₃ * ((b : ℝ) / a) ^ ((2 : ℝ) / 3) * (b : ℝ) ^ ((1 : ℝ) / 12) := by
    intro a b ha hb
    have h := sols3_bound a b ha hb (by norm_num : (0 : ℝ) < 1 / 156) hCdiv_pos hdiv
    refine ⟨h.1, ?_⟩
    have hexp : (13 : ℝ) * ((1 : ℝ) / 156) = (1 : ℝ) / 12 := by norm_num
    rw [hexp] at h
    exact h.2
  refine ⟨28 * C₃, by positivity, ?_⟩
  intro m n hm hn
  set x₀ : ℕ := n / m + 1
  set F : Finset ℕ := Finset.Icc x₀ (4 * n / m)
  set g : ℕ → Set (ℕ × ℕ × ℕ × ℕ) := fun x₁ =>
    (fun s : ℕ × ℕ × ℕ => (x₁, s)) '' sols3 (m * x₁ - n) (n * x₁)
  have hx1_pos : ∀ x₁ ∈ F, 1 ≤ x₁ ∧ n < m * x₁ ∧ m * x₁ ≤ 4 * n := by
    intro x₁ hx₁
    rw [Finset.mem_Icc] at hx₁
    have h1 : 1 ≤ x₁ := le_trans (Nat.succ_le_succ (Nat.zero_le _)) hx₁.1
    have hlt : n < m * x₁ := by
      have hdiv_lt : n < m * (n / m + 1) := by
        have := Nat.lt_div_mul_add (a := n) (b := m) hm
        nlinarith
      exact lt_of_lt_of_le hdiv_lt (Nat.mul_le_mul_left m hx₁.1)
    have hle : m * x₁ ≤ 4 * n := by
      calc m * x₁ ≤ m * (4 * n / m) := Nat.mul_le_mul_left m hx₁.2
        _ ≤ 4 * n := Nat.mul_div_le (4 * n) m
    exact ⟨h1, hlt, hle⟩
  have hsub : sols4 m n ⊆ ⋃ x₁ ∈ F, g x₁ := by
    intro ⟨x₁, x₂, x₃, x₄⟩ hsol
    rcases hsol with ⟨hx1, hx12, hx23, hx34, heq⟩
    dsimp only at hx1 hx12 hx23 hx34 heq
    have hx2 : 1 ≤ x₂ := le_trans hx1 hx12
    have hx3 : 1 ≤ x₃ := le_trans hx2 hx23
    have hx4 : 1 ≤ x₄ := le_trans hx3 hx34
    have hx1q : (0 : ℚ) < x₁ := by exact_mod_cast hx1
    have hnq : (0 : ℚ) < n := by exact_mod_cast hn
    have hlt_mn : n < m * x₁ := by
      have h1 : (1 : ℚ) / x₁ < (m : ℚ) / n := by
        have : (0 : ℚ) < 1 / x₂ + 1 / x₃ + 1 / x₄ := by positivity
        linarith
      rw [div_lt_div_iff₀ hx1q hnq] at h1
      exact_mod_cast (by linarith : (n : ℚ) < m * x₁)
    have hle_4n : m * x₁ ≤ 4 * n := by
      have h2 : (1 : ℚ) / x₂ ≤ 1 / x₁ := one_div_le_one_div_of_le hx1q (by exact_mod_cast hx12)
      have h3 : (1 : ℚ) / x₃ ≤ 1 / x₁ :=
        one_div_le_one_div_of_le hx1q (by exact_mod_cast le_trans hx12 hx23)
      have h4 : (1 : ℚ) / x₄ ≤ 1 / x₁ :=
        one_div_le_one_div_of_le hx1q (by exact_mod_cast le_trans (le_trans hx12 hx23) hx34)
      have hsum : (m : ℚ) / n ≤ 4 / x₁ := by
        have : (1 : ℚ) / x₁ + 1 / x₁ + 1 / x₁ + 1 / x₁ = 4 / x₁ := by ring
        linarith
      rw [div_le_div_iff₀ hnq hx1q] at hsum
      exact_mod_cast (by linarith : (m : ℚ) * x₁ ≤ 4 * n)
    have hx₁_mem : x₁ ∈ F := by
      rw [Finset.mem_Icc]
      constructor
      · have : n / m < x₁ := (Nat.div_lt_iff_lt_mul hm).mpr (by linarith)
        omega
      · exact (Nat.le_div_iff_mul_le hm).mpr (by linarith)
    rw [Set.mem_iUnion₂]
    refine ⟨x₁, hx₁_mem, (x₂, x₃, x₄), ?_, rfl⟩
    refine ⟨hx2, hx23, hx34, ?_⟩
    have hsub_eq : (1 : ℚ) / x₂ + 1 / x₃ + 1 / x₄ = (m : ℚ) / n - 1 / x₁ := by linarith
    rw [hsub_eq]
    have : (((m * x₁ - n : ℕ) : ℚ)) = (m : ℚ) * x₁ - n := by
      rw [Nat.cast_sub hlt_mn.le, Nat.cast_mul]
    rw [this, Nat.cast_mul]
    field_simp [hnq.ne', hx1q.ne']
  have hfin_g : ∀ x₁ ∈ F, (g x₁).Finite := by
    intro x₁ hx₁
    obtain ⟨h1, hlt, _⟩ := hx1_pos x₁ hx₁
    exact (hf3 (m * x₁ - n) (n * x₁) (by omega) (Nat.mul_pos hn h1)).1.image _
  obtain ⟨hfin4, hcard4⟩ := finite_and_ncard_le_sum_of_subset_biUnion hsub hfin_g
  refine ⟨hfin4, ?_⟩
  have hsum_R : ((sols4 m n).ncard : ℝ) ≤ ∑ x₁ ∈ F, ((sols3 (m * x₁ - n) (n * x₁)).ncard : ℝ) := by
    calc ((sols4 m n).ncard : ℝ)
        ≤ (∑ x₁ ∈ F, (g x₁).ncard : ℕ) := by exact_mod_cast hcard4
      _ = ∑ x₁ ∈ F, ((g x₁).ncard : ℝ) := by push_cast; rfl
      _ ≤ ∑ x₁ ∈ F, ((sols3 (m * x₁ - n) (n * x₁)).ncard : ℝ) := by
          apply Finset.sum_le_sum
          intro x₁ hx₁
          obtain ⟨h1, hlt, _⟩ := hx1_pos x₁ hx₁
          have hfin3 := (hf3 (m * x₁ - n) (n * x₁) (by omega) (Nat.mul_pos hn h1)).1
          exact_mod_cast Set.ncard_image_le hfin3
  by_cases hFempty : 4 * n / m < x₀
  · have hFe : F = ∅ := Finset.Icc_eq_empty_of_lt hFempty
    rw [hFe, Finset.sum_empty] at hsum_R
    exact le_trans hsum_R (by positivity)
  push Not at hFempty
  have hsplit : F = insert x₀ (Finset.Icc (x₀ + 1) (4 * n / m)) := by
    ext a
    simp only [F, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hx₀_not_mem : x₀ ∉ Finset.Icc (x₀ + 1) (4 * n / m) := by
    simp
  rw [hsplit, Finset.sum_insert hx₀_not_mem] at hsum_R
  have hx₀_in_F : x₀ ∈ F := Finset.mem_Icc.mpr ⟨le_refl _, hFempty⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  -- Bound the j = 0 term (x₁ = x₀)
  have hterm0 : ((sols3 (m * x₀ - n) (n * x₀)).ncard : ℝ) ≤
      4 * C₃ * (n : ℝ) ^ ((11 : ℝ) / 6) := by
    obtain ⟨h1, hlt, hle⟩ := hx1_pos x₀ hx₀_in_F
    have h3 := (hf3 (m * x₀ - n) (n * x₀) (by omega) (Nat.mul_pos hn h1)).2
    have hb_le : ((n * x₀ : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
      have : n * x₀ ≤ 4 * n ^ 2 := by
        have : x₀ ≤ 4 * n := by nlinarith
        nlinarith
      exact_mod_cast this
    have ha_ge1 : (1 : ℝ) ≤ ((m * x₀ - n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m * x₀ - n)
    have hdiv_le : ((n * x₀ : ℕ) : ℝ) / ((m * x₀ - n : ℕ) : ℝ) ≤ ((n * x₀ : ℕ) : ℝ) :=
      div_le_self (Nat.cast_nonneg _) ha_ge1
    have hb_pos : (0 : ℝ) < ((n * x₀ : ℕ) : ℝ) := by positivity
    have hrpow_combine : ((n * x₀ : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * ((n * x₀ : ℕ) : ℝ) ^ ((1 : ℝ) / 12) =
        ((n * x₀ : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
      rw [← Real.rpow_add hb_pos]; norm_num
    have h4_34 : (4 : ℝ) ^ ((3 : ℝ) / 4) ≤ 4 := by
      calc (4 : ℝ) ^ ((3 : ℝ) / 4) ≤ (4 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := Real.rpow_one _
    have hn_exp : (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) ^ ((11 : ℝ) / 6) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
    calc ((sols3 (m * x₀ - n) (n * x₀)).ncard : ℝ)
        ≤ C₃ * (((n * x₀ : ℕ) : ℝ) / ((m * x₀ - n : ℕ) : ℝ)) ^ ((2 : ℝ) / 3) *
            ((n * x₀ : ℕ) : ℝ) ^ ((1 : ℝ) / 12) := h3
      _ ≤ C₃ * ((n * x₀ : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * ((n * x₀ : ℕ) : ℝ) ^ ((1 : ℝ) / 12) := by
          gcongr
      _ = C₃ * (((n * x₀ : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * ((n * x₀ : ℕ) : ℝ) ^ ((1 : ℝ) / 12)) := by
          ring
      _ = C₃ * ((n * x₀ : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by rw [hrpow_combine]
      _ ≤ C₃ * (4 * (n : ℝ) ^ 2) ^ ((3 : ℝ) / 4) := by gcongr
      _ = C₃ * ((4 : ℝ) ^ ((3 : ℝ) / 4) * ((n : ℝ) ^ 2) ^ ((3 : ℝ) / 4)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]
      _ = C₃ * ((4 : ℝ) ^ ((3 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 2)) := by
          rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
          norm_num
      _ ≤ C₃ * (4 * (n : ℝ) ^ ((11 : ℝ) / 6)) := by gcongr
      _ = 4 * C₃ * (n : ℝ) ^ ((11 : ℝ) / 6) := by ring
  -- Bound the tail sum x₁ ∈ Icc (x₀ + 1) (4 * n / m)
  set J : ℕ := 4 * n / m - x₀
  have htail_eq : ∑ x₁ ∈ Finset.Icc (x₀ + 1) (4 * n / m), ((sols3 (m * x₁ - n) (n * x₁)).ncard : ℝ) =
      ∑ j ∈ Finset.range J, ((sols3 (m * (x₀ + j + 1) - n) (n * (x₀ + j + 1))).ncard : ℝ) := by
    apply Finset.sum_nbij' (fun x₁ => x₁ - (x₀ + 1)) (fun j => x₀ + j + 1)
    · intro x₁ hx₁; rw [Finset.mem_Icc] at hx₁; rw [Finset.mem_range]; omega
    · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
    · intro x₁ hx₁; rw [Finset.mem_Icc] at hx₁; omega
    · intro j _; omega
    · intro x₁ hx₁
      rw [Finset.mem_Icc] at hx₁
      have heq : x₀ + (x₁ - (x₀ + 1)) + 1 = x₁ := by omega
      rw [heq]
  have hterm_j : ∀ j ∈ Finset.range J,
      ((sols3 (m * (x₀ + j + 1) - n) (n * (x₀ + j + 1))).ncard : ℝ) ≤
        2 * C₃ * (4 : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) / m) ^ ((4 : ℝ) / 3) *
          (n : ℝ) ^ ((1 : ℝ) / 6) * ((j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 3) := by
    intro j hj
    rw [Finset.mem_range] at hj
    set x₁ := x₀ + j + 1
    have hx₁_in_F : x₁ ∈ F := by rw [Finset.mem_Icc]; omega
    obtain ⟨h1, hlt, hle⟩ := hx1_pos x₁ hx₁_in_F
    have h3 := (hf3 (m * x₁ - n) (n * x₁) (by omega) (Nat.mul_pos hn h1)).2
    have hx₁_le_real : (x₁ : ℝ) ≤ 4 * (n : ℝ) / m := by
      rw [le_div_iff₀ hm_pos]
      exact_mod_cast (by linarith : x₁ * m ≤ 4 * n)
    have hb_le_nm : ((n * x₁ : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ 2 / m := by
      push_cast
      calc (n : ℝ) * (x₁ : ℝ) ≤ (n : ℝ) * (4 * (n : ℝ) / m) :=
            mul_le_mul_of_nonneg_left hx₁_le_real (Nat.cast_nonneg _)
        _ = 4 * (n : ℝ) ^ 2 / m := by ring
    have hb_le_n2 : ((n * x₁ : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
      calc ((n * x₁ : ℕ) : ℝ) ≤ 4 * (n : ℝ) ^ 2 / m := hb_le_nm
        _ ≤ 4 * (n : ℝ) ^ 2 := div_le_self (by positivity) hm_ge1
    have ha_ge : m * (j + 1) ≤ m * x₁ - n := by
      have hmx₀ : n < m * x₀ := (hx1_pos x₀ hx₀_in_F).2.1
      have : m * x₁ = m * x₀ + m * (j + 1) := by dsimp only [x₁]; ring
      omega
    have ha_ge_real : (m : ℝ) * ((j + 1 : ℕ) : ℝ) ≤ ((m * x₁ - n : ℕ) : ℝ) := by
      exact_mod_cast ha_ge
    have hdiv_le : ((n * x₁ : ℕ) : ℝ) / ((m * x₁ - n : ℕ) : ℝ) ≤
        4 * ((n : ℝ) / m) ^ 2 * ((j + 1 : ℕ) : ℝ)⁻¹ := by
      have hmj_pos : (0 : ℝ) < (m : ℝ) * ((j + 1 : ℕ) : ℝ) := by positivity
      calc ((n * x₁ : ℕ) : ℝ) / ((m * x₁ - n : ℕ) : ℝ)
          ≤ (4 * (n : ℝ) ^ 2 / m) / ((m : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
            exact div_le_div₀ (by positivity) hb_le_nm hmj_pos ha_ge_real
        _ = 4 * ((n : ℝ) / m) ^ 2 * ((j + 1 : ℕ) : ℝ)⁻¹ := by
            field_simp [hm_pos.ne']
    have hrpow1 : (((n * x₁ : ℕ) : ℝ) / ((m * x₁ - n : ℕ) : ℝ)) ^ ((2 : ℝ) / 3) ≤
        (4 : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) / m) ^ ((4 : ℝ) / 3) *
          ((j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 3) := by
      calc (((n * x₁ : ℕ) : ℝ) / ((m * x₁ - n : ℕ) : ℝ)) ^ ((2 : ℝ) / 3)
          ≤ (4 * ((n : ℝ) / m) ^ 2 * ((j + 1 : ℕ) : ℝ)⁻¹) ^ ((2 : ℝ) / 3) :=
            Real.rpow_le_rpow (by positivity) hdiv_le (by norm_num)
        _ = (4 * ((n : ℝ) / m) ^ 2) ^ ((2 : ℝ) / 3) * (((j + 1 : ℕ) : ℝ)⁻¹) ^ ((2 : ℝ) / 3) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ = (4 : ℝ) ^ ((2 : ℝ) / 3) * (((n : ℝ) / m) ^ 2) ^ ((2 : ℝ) / 3) *
              ((j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 3) := by
            rw [Real.mul_rpow (by norm_num) (by positivity),
              Real.inv_rpow (Nat.cast_nonneg _), ← Real.rpow_neg (Nat.cast_nonneg _)]
            ring_nf
        _ = (4 : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) / m) ^ ((4 : ℝ) / 3) *
              ((j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 3) := by
            rw [← Real.rpow_natCast ((n : ℝ) / m) 2, ← Real.rpow_mul (by positivity)]
            norm_num
    have hrpow2 : ((n * x₁ : ℕ) : ℝ) ^ ((1 : ℝ) / 12) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 6) := by
      have h4_12 : (4 : ℝ) ^ ((1 : ℝ) / 12) ≤ 2 := by
        have h1 : (4 : ℝ) ^ ((1 : ℝ) / 12) ≤ (4 : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        have h2 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num)]
          norm_num
        linarith
      calc ((n * x₁ : ℕ) : ℝ) ^ ((1 : ℝ) / 12)
          ≤ (4 * (n : ℝ) ^ 2) ^ ((1 : ℝ) / 12) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hb_le_n2 (by norm_num)
        _ = (4 : ℝ) ^ ((1 : ℝ) / 12) * ((n : ℝ) ^ 2) ^ ((1 : ℝ) / 12) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ = (4 : ℝ) ^ ((1 : ℝ) / 12) * (n : ℝ) ^ ((1 : ℝ) / 6) := by
            rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
            norm_num
        _ ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 6) := by gcongr
    calc ((sols3 (m * x₁ - n) (n * x₁)).ncard : ℝ)
        ≤ C₃ * (((n * x₁ : ℕ) : ℝ) / ((m * x₁ - n : ℕ) : ℝ)) ^ ((2 : ℝ) / 3) *
            ((n * x₁ : ℕ) : ℝ) ^ ((1 : ℝ) / 12) := h3
      _ ≤ C₃ * ((4 : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) / m) ^ ((4 : ℝ) / 3) *
            ((j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 3)) * (2 * (n : ℝ) ^ ((1 : ℝ) / 6)) := by
          gcongr
      _ = 2 * C₃ * (4 : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) / m) ^ ((4 : ℝ) / 3) *
            (n : ℝ) ^ ((1 : ℝ) / 6) * ((j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 3) := by ring
  have htail_bound : ∑ x₁ ∈ Finset.Icc (x₀ + 1) (4 * n / m),
      ((sols3 (m * x₁ - n) (n * x₁)).ncard : ℝ) ≤ 24 * C₃ * (n : ℝ) ^ ((11 : ℝ) / 6) := by
    rw [htail_eq]
    have hJ_le : (J : ℝ) ≤ 4 * ((n : ℝ) / m) := by
      have hJ_nat : J * m ≤ 4 * n := by
        have : J ≤ 4 * n / m := Nat.sub_le _ _
        calc J * m ≤ (4 * n / m) * m := Nat.mul_le_mul_right m this
          _ ≤ 4 * n := Nat.div_mul_le_self (4 * n) m
      rw [mul_div_assoc', le_div_iff₀ hm_pos]
      exact_mod_cast hJ_nat
    have hJ_rpow : (J : ℝ) ^ ((1 : ℝ) / 3) ≤ (4 : ℝ) ^ ((1 : ℝ) / 3) * ((n : ℝ) / m) ^ ((1 : ℝ) / 3) := by
      calc (J : ℝ) ^ ((1 : ℝ) / 3) ≤ (4 * ((n : ℝ) / m)) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hJ_le (by norm_num)
        _ = (4 : ℝ) ^ ((1 : ℝ) / 3) * ((n : ℝ) / m) ^ ((1 : ℝ) / 3) :=
            Real.mul_rpow (by norm_num) (by positivity)
    have h4_comb : (4 : ℝ) ^ ((2 : ℝ) / 3) * (4 : ℝ) ^ ((1 : ℝ) / 3) = 4 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    have hnm_pos : (0 : ℝ) < (n : ℝ) / m := div_pos hn_pos hm_pos
    have hnm_comb : ((n : ℝ) / m) ^ ((4 : ℝ) / 3) * ((n : ℝ) / m) ^ ((1 : ℝ) / 3) =
        ((n : ℝ) / m) ^ ((5 : ℝ) / 3) := by
      rw [← Real.rpow_add hnm_pos]; norm_num
    have hnm_le_n : ((n : ℝ) / m) ^ ((5 : ℝ) / 3) ≤ (n : ℝ) ^ ((5 : ℝ) / 3) :=
      Real.rpow_le_rpow (by positivity) (div_le_self (Nat.cast_nonneg _) hm_ge1) (by norm_num)
    have hn_comb : (n : ℝ) ^ ((5 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 6) = (n : ℝ) ^ ((11 : ℝ) / 6) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    calc ∑ j ∈ Finset.range J, ((sols3 (m * (x₀ + j + 1) - n) (n * (x₀ + j + 1))).ncard : ℝ)
        ≤ ∑ j ∈ Finset.range J,
            (2 * C₃ * (4 : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) / m) ^ ((4 : ℝ) / 3) *
              (n : ℝ) ^ ((1 : ℝ) / 6) * ((j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 3)) :=
          Finset.sum_le_sum hterm_j
      _ = 2 * C₃ * (4 : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) / m) ^ ((4 : ℝ) / 3) *
            (n : ℝ) ^ ((1 : ℝ) / 6) * ∑ j ∈ Finset.range J, ((j + 1 : ℕ) : ℝ) ^ (-(2 : ℝ) / 3) := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * C₃ * (4 : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) / m) ^ ((4 : ℝ) / 3) *
            (n : ℝ) ^ ((1 : ℝ) / 6) * (3 * (J : ℝ) ^ ((1 : ℝ) / 3)) := by
          gcongr
          exact sum_rpow_neg_two_thirds_le J
      _ ≤ 2 * C₃ * (4 : ℝ) ^ ((2 : ℝ) / 3) * ((n : ℝ) / m) ^ ((4 : ℝ) / 3) *
            (n : ℝ) ^ ((1 : ℝ) / 6) * (3 * ((4 : ℝ) ^ ((1 : ℝ) / 3) * ((n : ℝ) / m) ^ ((1 : ℝ) / 3))) := by
          gcongr
      _ = 6 * C₃ * ((4 : ℝ) ^ ((2 : ℝ) / 3) * (4 : ℝ) ^ ((1 : ℝ) / 3)) *
            (((n : ℝ) / m) ^ ((4 : ℝ) / 3) * ((n : ℝ) / m) ^ ((1 : ℝ) / 3)) * (n : ℝ) ^ ((1 : ℝ) / 6) := by
          ring
      _ = 24 * C₃ * ((n : ℝ) / m) ^ ((5 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 6) := by
          rw [h4_comb, hnm_comb]; ring
      _ ≤ 24 * C₃ * (n : ℝ) ^ ((5 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 6) := by gcongr
      _ = 24 * C₃ * ((n : ℝ) ^ ((5 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 6)) := by ring
      _ = 24 * C₃ * (n : ℝ) ^ ((11 : ℝ) / 6) := by rw [hn_comb]
  linarith

/- Section 6: Upper bound on `Erdos148.F k` and final theorem -/

def prefixes (k r : ℕ) : Finset (Fin r → ℕ) :=
  Fintype.piFinset fun i : Fin r => Finset.Icc 1 (k * Erdos148.u i.1)

def prefixProd {r : ℕ} (p : Fin r → ℕ) : ℕ :=
  ∏ i : Fin r, p i

def prefixRemNum {r : ℕ} (p : Fin r → ℕ) : ℕ :=
  prefixProd p - ∑ i : Fin r, ∏ j ∈ Finset.univ.erase i, p j

def mkFinset {r : ℕ} (p : Fin r → ℕ) (q : ℕ × ℕ × ℕ × ℕ) : Finset ℕ :=
  (Finset.univ.image p) ∪ {q.1, q.2.1, q.2.2.1, q.2.2.2}

lemma card_prefixes_le (k r : ℕ) : (prefixes k r).card ≤ k ^ r * Erdos148.u r := by
  rw [prefixes, Fintype.card_piFinset]
  have h1 : ∏ i : Fin r, (Finset.Icc 1 (k * Erdos148.u i.1)).card =
      ∏ i : Fin r, (k * Erdos148.u i.1) := by
    apply Finset.prod_congr rfl
    intro i _
    rw [Nat.card_Icc]
    simp
  rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h2 : ∏ i : Fin r, Erdos148.u i.1 = ∏ i ∈ Finset.range r, Erdos148.u i :=
    Fin.prod_univ_eq_prod_range Erdos148.u r
  rw [h2]
  exact Nat.mul_le_mul_left (k ^ r) (prod_u_le r)

lemma prefixProd_bounds {k r : ℕ} {p : Fin r → ℕ} (hp : p ∈ prefixes k r) :
    1 ≤ prefixProd p ∧ prefixProd p ≤ k ^ r * Erdos148.u r := by
  rw [prefixes, Fintype.mem_piFinset] at hp
  constructor
  · exact Finset.prod_pos fun i _ => lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp (hp i)).1
  · calc prefixProd p = ∏ i : Fin r, p i := rfl
      _ ≤ ∏ i : Fin r, (k * Erdos148.u i.1) :=
          Finset.prod_le_prod' fun i _ => (Finset.mem_Icc.mp (hp i)).2
      _ = k ^ r * ∏ i : Fin r, Erdos148.u i.1 := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = k ^ r * ∏ i ∈ Finset.range r, Erdos148.u i := by
          rw [Fin.prod_univ_eq_prod_range Erdos148.u r]
      _ ≤ k ^ r * Erdos148.u r := Nat.mul_le_mul_left _ (prod_u_le r)

lemma F_le_of_sols4_bound {C₄ : ℝ} (hC₄_pos : 0 < C₄)
    (hsols4 : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n →
      (sols4 m n).Finite ∧ ((sols4 m n).ncard : ℝ) ≤ C₄ * (n : ℝ) ^ ((11 : ℝ) / 6))
    (k : ℕ) (hk : 5 ≤ k) :
    (Erdos148.F k : ℝ) ≤ C₄ * ((k ^ (k - 4) * Erdos148.u (k - 4) : ℕ) : ℝ) ^ ((17 : ℝ) / 6) := by
  set r : ℕ := k - 4
  have hrk : r + 4 = k := by omega
  set E : Set (Finset ℕ) := {S : Finset ℕ | S.card = k ∧ 0 ∉ S ∧ ∑ n ∈ S, (1 : ℚ) / n = 1}
  set g : (Fin r → ℕ) → Set (Finset ℕ) := fun p =>
    if 1 ≤ prefixRemNum p then
      mkFinset p '' sols4 (prefixRemNum p) (prefixProd p)
    else ∅
  have hsub : E ⊆ ⋃ p ∈ prefixes k r, g p := by
    intro S hS
    rcases hS with ⟨hcard, h0, hsum⟩
    set e : Fin k ↪o ℕ := S.orderEmbOfFin hcard
    set x : ℕ → ℕ := fun i => if h : i < k then e ⟨i, h⟩ else 0
    have hx_mem : ∀ i (hi : i < k), x i ∈ S := by
      intro i hi
      simp only [x, dif_pos hi]
      exact S.orderEmbOfFin_mem hcard ⟨i, hi⟩
    have hx_pos : ∀ i < k, 1 ≤ x i := by
      intro i hi
      have hne : x i ≠ 0 := fun hzero => h0 (hzero ▸ hx_mem i hi)
      omega
    have hx_mono : ∀ i j, i ≤ j → j < k → x i ≤ x j := by
      intro i j hij hj
      have hi : i < k := lt_of_le_of_lt hij hj
      simp only [x, dif_pos hi, dif_pos hj]
      exact e.monotone (Fin.mk_le_mk.mpr hij)
    have hsum_range : ∑ i ∈ Finset.range k, (1 : ℚ) / x i = 1 := by
      have h1 : ∑ i : Fin k, (1 : ℚ) / e i = ∑ n ∈ S, (1 : ℚ) / n := by
        have himg : Finset.univ.image e = S := by
          ext a
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩; exact S.orderEmbOfFin_mem hcard i
          · intro ha
            have hrange : Set.range e = (S : Set ℕ) := S.range_orderEmbOfFin hcard
            have : a ∈ Set.range e := hrange ▸ ha
            exact this
        rw [← himg, Finset.sum_image]
        intro a _ b _ hab
        exact e.injective hab
      rw [← Fin.sum_univ_eq_sum_range (fun i => (1 : ℚ) / x i) k]
      have h2 : ∑ i : Fin k, (1 : ℚ) / x i.1 = ∑ i : Fin k, (1 : ℚ) / e i := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [x, dif_pos i.2]
      rw [h2, h1, hsum]
    set p : Fin r → ℕ := fun i => x i.1
    set q : ℕ × ℕ × ℕ × ℕ := (x r, x (r + 1), x (r + 2), x (r + 3))
    have hp_mem : p ∈ prefixes k r := by
      rw [prefixes, Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hi_k : i.1 < k := by omega
      refine ⟨hx_pos i.1 hi_k, ?_⟩
      have hlt_i : ∑ j ∈ Finset.range i.1, (1 : ℚ) / x j < 1 := by
        have hpart : ∑ j ∈ Finset.range i.1, (1 : ℚ) / x j + (1 : ℚ) / x i.1 ≤
            ∑ j ∈ Finset.range k, (1 : ℚ) / x j := by
          rw [← Finset.sum_range_succ]
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : i.1 + 1 ≤ k))
          intro j _ _; positivity
        have hxip : (0 : ℚ) < 1 / x i.1 := by
          have : (0 : ℚ) < x i.1 := by exact_mod_cast hx_pos i.1 hi_k
          positivity
        linarith
      have hcurt := curtiss_theorem i.1 x
        (fun j hj => hx_pos j (lt_trans hj hi_k))
        (fun a b hab hb => hx_mono a b hab (lt_trans hb hi_k)) hlt_i
      have hrem_eq : 1 - ∑ j ∈ Finset.range i.1, (1 : ℚ) / x j =
          ∑ j ∈ Finset.Ico i.1 k, (1 : ℚ) / x j := by
        have hsplit : ∑ j ∈ Finset.range i.1, (1 : ℚ) / x j +
            ∑ j ∈ Finset.Ico i.1 k, (1 : ℚ) / x j = ∑ j ∈ Finset.range k, (1 : ℚ) / x j := by
          have hdisj : Disjoint (Finset.range i.1) (Finset.Ico i.1 k) := by
            rw [Finset.disjoint_left]
            intro a ha hb
            rw [Finset.mem_range] at ha; rw [Finset.mem_Ico] at hb; omega
          rw [← Finset.sum_union hdisj]
          congr 1
          ext a
          simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
          omega
        linarith
      have hrem_le : ∑ j ∈ Finset.Ico i.1 k, (1 : ℚ) / x j ≤ (k : ℚ) / x i.1 := by
        have hxip : (0 : ℚ) < x i.1 := by exact_mod_cast hx_pos i.1 hi_k
        calc ∑ j ∈ Finset.Ico i.1 k, (1 : ℚ) / x j
            ≤ ∑ _j ∈ Finset.Ico i.1 k, (1 : ℚ) / x i.1 := by
              apply Finset.sum_le_sum
              intro j hj
              rw [Finset.mem_Ico] at hj
              exact one_div_le_one_div_of_le hxip (by exact_mod_cast hx_mono i.1 j hj.1 hj.2)
          _ = ((Finset.Ico i.1 k).card : ℚ) * ((1 : ℚ) / x i.1) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((k - i.1 : ℕ) : ℚ) / x i.1 := by rw [Nat.card_Ico]; ring
          _ ≤ (k : ℚ) / x i.1 := by
              apply div_le_div_of_nonneg_right _ hxip.le
              exact_mod_cast Nat.sub_le k i.1
      have hineq : (1 : ℚ) / Erdos148.u i.1 ≤ (k : ℚ) / x i.1 := by linarith
      have hupos : (0 : ℚ) < Erdos148.u i.1 := by exact_mod_cast u_pos i.1
      have hxip : (0 : ℚ) < x i.1 := by exact_mod_cast hx_pos i.1 hi_k
      rw [div_le_div_iff₀ hupos hxip] at hineq
      exact_mod_cast (by linarith : (x i.1 : ℚ) ≤ k * Erdos148.u i.1)
    have hq_sum : (1 : ℚ) / x r + 1 / x (r + 1) + 1 / x (r + 2) + 1 / x (r + 3) =
        1 - ∑ i : Fin r, (1 : ℚ) / p i := by
      have h1 : ∑ i ∈ Finset.range k, (1 : ℚ) / x i =
          (∑ i ∈ Finset.range r, (1 : ℚ) / x i) +
            (1 / x r + 1 / x (r + 1) + 1 / x (r + 2) + 1 / x (r + 3)) := by
        rw [← hrk]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        ring
      have h2 : ∑ i : Fin r, (1 : ℚ) / p i = ∑ i ∈ Finset.range r, (1 : ℚ) / x i :=
        Fin.sum_univ_eq_sum_range (fun i => (1 : ℚ) / x i) r
      linarith
    have hsum_p_lt : ∑ i : Fin r, (1 : ℚ) / p i < 1 := by
      have hxr : (0 : ℚ) < x r := by exact_mod_cast hx_pos r (by omega)
      have hxr1 : (0 : ℚ) < x (r + 1) := by exact_mod_cast hx_pos (r + 1) (by omega)
      have hxr2 : (0 : ℚ) < x (r + 2) := by exact_mod_cast hx_pos (r + 2) (by omega)
      have hxr3 : (0 : ℚ) < x (r + 3) := by exact_mod_cast hx_pos (r + 3) (by omega)
      have : (0 : ℚ) < 1 / x r + 1 / x (r + 1) + 1 / x (r + 2) + 1 / x (r + 3) := by positivity
      linarith
    have hP_pos : 0 < prefixProd p := (prefixProd_bounds hp_mem).1
    have hP_q : (0 : ℚ) < prefixProd p := by exact_mod_cast hP_pos
    set Qp : ℕ := ∑ i : Fin r, ∏ j ∈ Finset.univ.erase i, p j
    have hPQ : (prefixProd p : ℚ) * (∑ i : Fin r, (1 : ℚ) / p i) = (Qp : ℚ) := by
      rw [Finset.mul_sum]
      push_cast [prefixProd, Qp]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpi : (p i : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt (hx_pos i.1 (by omega)))
      rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin r => (p j : ℚ)) (Finset.mem_univ i)]
      field_simp [hpi]
    have hQp_lt : Qp < prefixProd p := by
      have : (Qp : ℚ) < (prefixProd p : ℚ) := by rw [← hPQ]; nlinarith
      exact_mod_cast this
    have ha_pos : 1 ≤ prefixRemNum p := by
      change 1 ≤ prefixProd p - Qp
      omega
    have hrem_rat : (prefixRemNum p : ℚ) / (prefixProd p : ℚ) = 1 - ∑ i : Fin r, (1 : ℚ) / p i := by
      change ((prefixProd p - Qp : ℕ) : ℚ) / (prefixProd p : ℚ) = 1 - ∑ i : Fin r, (1 : ℚ) / p i
      rw [Nat.cast_sub hQp_lt.le, div_eq_iff hP_q.ne']
      linarith
    have hq_sol4 : q ∈ sols4 (prefixRemNum p) (prefixProd p) := by
      refine ⟨hx_pos r (by omega), hx_mono r (r + 1) (by omega) (by omega),
        hx_mono (r + 1) (r + 2) (by omega) (by omega),
        hx_mono (r + 2) (r + 3) (by omega) (by omega), ?_⟩
      dsimp only [q]
      linarith
    have hmk : mkFinset p q = S := by
      ext a
      simp only [mkFinset, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (⟨i, rfl⟩ | rfl | rfl | rfl | rfl)
        · exact hx_mem i.1 (by omega)
        · exact hx_mem r (by omega)
        · exact hx_mem (r + 1) (by omega)
        · exact hx_mem (r + 2) (by omega)
        · exact hx_mem (r + 3) (by omega)
      · intro ha
        have hrange : Set.range e = (S : Set ℕ) := S.range_orderEmbOfFin hcard
        have : a ∈ Set.range e := hrange ▸ ha
        rcases this with ⟨j, rfl⟩
        by_cases hjr : j.1 < r
        · left
          refine ⟨⟨j.1, hjr⟩, ?_⟩
          simp only [p, x, dif_pos j.2]
        · right
          have hj_cases : j.1 = r ∨ j.1 = r + 1 ∨ j.1 = r + 2 ∨ j.1 = r + 3 := by omega
          rcases hj_cases with h | h | h | h
          · left; simp only [q, x, dif_pos (by omega : r < k)]; congr 1; exact Fin.ext h
          · right; left; simp only [q, x, dif_pos (by omega : r + 1 < k)]; congr 1; exact Fin.ext h
          · right; right; left; simp only [q, x, dif_pos (by omega : r + 2 < k)]; congr 1; exact Fin.ext h
          · right; right; right; simp only [q, x, dif_pos (by omega : r + 3 < k)]; congr 1; exact Fin.ext h
    rw [Set.mem_iUnion₂]
    refine ⟨p, hp_mem, ?_⟩
    simp only [g, if_pos ha_pos]
    exact ⟨q, hq_sol4, hmk⟩
  have hfin_g : ∀ p ∈ prefixes k r, (g p).Finite := by
    intro p hp
    simp only [g]
    split_ifs with ha
    · exact (hsols4 (prefixRemNum p) (prefixProd p) ha (prefixProd_bounds hp).1).1.image _
    · exact Set.finite_empty
  obtain ⟨_, hcardE⟩ := finite_and_ncard_le_sum_of_subset_biUnion hsub hfin_g
  set B : ℕ := k ^ r * Erdos148.u r
  have hB_pos : 0 < B := Nat.mul_pos (pow_pos (by omega) r) (u_pos r)
  have hB_R_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
  have hterm_p : ∀ p ∈ prefixes k r, ((g p).ncard : ℝ) ≤ C₄ * (B : ℝ) ^ ((11 : ℝ) / 6) := by
    intro p hp
    simp only [g]
    split_ifs with ha
    · have hb_bounds := prefixProd_bounds hp
      have h4 := hsols4 (prefixRemNum p) (prefixProd p) ha hb_bounds.1
      calc ((mkFinset p '' sols4 (prefixRemNum p) (prefixProd p)).ncard : ℝ)
          ≤ ((sols4 (prefixRemNum p) (prefixProd p)).ncard : ℝ) := by
            exact_mod_cast Set.ncard_image_le h4.1
        _ ≤ C₄ * ((prefixProd p : ℕ) : ℝ) ^ ((11 : ℝ) / 6) := h4.2
        _ ≤ C₄ * (B : ℝ) ^ ((11 : ℝ) / 6) := by
            gcongr
            exact_mod_cast hb_bounds.2
    · simp only [Set.ncard_empty, Nat.cast_zero]; positivity
  calc (Erdos148.F k : ℝ) = (E.ncard : ℝ) := rfl
    _ ≤ (∑ p ∈ prefixes k r, (g p).ncard : ℕ) := by exact_mod_cast hcardE
    _ = ∑ p ∈ prefixes k r, ((g p).ncard : ℝ) := by push_cast; rfl
    _ ≤ ∑ _p ∈ prefixes k r, (C₄ * (B : ℝ) ^ ((11 : ℝ) / 6)) := Finset.sum_le_sum hterm_p
    _ = ((prefixes k r).card : ℝ) * (C₄ * (B : ℝ) ^ ((11 : ℝ) / 6)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (B : ℝ) * (C₄ * (B : ℝ) ^ ((11 : ℝ) / 6)) := by
        gcongr
        exact_mod_cast card_prefixes_le k r
    _ = C₄ * ((B : ℝ) ^ (1 : ℝ) * (B : ℝ) ^ ((11 : ℝ) / 6)) := by rw [Real.rpow_one]; ring
    _ = C₄ * (B : ℝ) ^ ((17 : ℝ) / 6) := by
        rw [← Real.rpow_add hB_R_pos]; norm_num

lemma cube_le_two_pow (k : ℕ) (hk : 10 ≤ k) : k ^ 3 ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h1 : (m + 1) ^ 3 ≤ 2 * m ^ 3 := by
      have hsq : 3 * m ^ 2 + 3 * m + 1 ≤ m ^ 3 := by
        have hm2 : 4 * m ^ 2 ≤ m ^ 3 := by nlinarith
        nlinarith
      calc (m + 1) ^ 3 = m ^ 3 + (3 * m ^ 2 + 3 * m + 1) := by ring
        _ ≤ m ^ 3 + m ^ 3 := Nat.add_le_add_left hsq _
        _ = 2 * m ^ 3 := by ring
    calc (m + 1) ^ 3 ≤ 2 * m ^ 3 := h1
      _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (m + 1) := by ring

lemma upper_bound_eventually :
    ∀ᶠ k : ℕ in atTop, (Erdos148.F k : ℝ) ≤ Erdos148.c₀ ^ ((1 / 5 : ℝ) * 2 ^ k) := by
  obtain ⟨C₄, hC₄_pos, hsols4⟩ := sols4_exists_bound
  have hc0_gt1 : (1 : ℝ) < Erdos148.c₀ := one_lt_c0
  have hc0_pos : (0 : ℝ) < Erdos148.c₀ := lt_trans zero_lt_one hc0_gt1
  have hlog_c0 : 0 < Real.log Erdos148.c₀ := Real.log_pos hc0_gt1
  set α : ℝ := ((11 : ℝ) / 480) * Real.log Erdos148.c₀
  have hα_pos : 0 < α := by positivity
  set K₀ : ℕ := max 10 (⌈(max 0 (Real.log C₄) + 3) / α⌉₊ + 1)
  rw [Filter.eventually_atTop]
  refine ⟨K₀, ?_⟩
  intro k hk
  have hk10 : 10 ≤ k := le_trans (le_max_left _ _) hk
  have hk5 : 5 ≤ k := by omega
  have hk_gt : (max 0 (Real.log C₄) + 3) / α ≤ (k : ℝ) := by
    have h1 : (max 0 (Real.log C₄) + 3) / α ≤ (⌈(max 0 (Real.log C₄) + 3) / α⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h2 : ⌈(max 0 (Real.log C₄) + 3) / α⌉₊ ≤ k := by omega
    exact le_trans h1 (by exact_mod_cast h2)
  set r := k - 4
  have hrk : r + 4 = k := by omega
  have hF := F_le_of_sols4_bound hC₄_pos hsols4 k hk5
  have hkr_le : ((k ^ r : ℕ) : ℝ) ≤ ((k : ℝ) ^ k) := by
    push_cast
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ k)) (Nat.sub_le k 4)
  have hkk_exp : (k : ℝ) ^ k ≤ Real.exp ((k : ℝ) ^ 2) := by
    have hk_exp : (k : ℝ) ≤ Real.exp (k : ℝ) := by linarith [Real.add_one_le_exp (k : ℝ)]
    calc (k : ℝ) ^ k ≤ (Real.exp (k : ℝ)) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hk_exp k
      _ = Real.exp ((k : ℝ) * (k : ℝ)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp ((k : ℝ) ^ 2) := by ring_nf
  have hkk_rpow : ((k : ℝ) ^ k) ^ ((17 : ℝ) / 6) ≤ Real.exp (3 * (k : ℝ) ^ 2) := by
    have h1 : ((k : ℝ) ^ k) ^ ((17 : ℝ) / 6) ≤ (Real.exp ((k : ℝ) ^ 2)) ^ ((17 : ℝ) / 6) :=
      Real.rpow_le_rpow (by positivity) hkk_exp (by norm_num)
    have h2 : (Real.exp ((k : ℝ) ^ 2)) ^ ((17 : ℝ) / 6) = Real.exp (((17 : ℝ) / 6) * (k : ℝ) ^ 2) := by
      rw [← Real.exp_mul]; ring_nf
    rw [h2] at h1
    refine le_trans h1 (Real.exp_le_exp.mpr ?_)
    have : (0 : ℝ) ≤ (k : ℝ) ^ 2 := sq_nonneg _
    linarith
  have hur : (Erdos148.u r : ℝ) ≤ Erdos148.c₀ ^ (2 ^ r : ℕ) := u_le_c0_pow r
  have hur_rpow : ((Erdos148.u r : ℝ)) ^ ((17 : ℝ) / 6) ≤
      Erdos148.c₀ ^ (((17 : ℝ) / 96) * (2 : ℝ) ^ k) := by
    have h2r : ((2 ^ r : ℕ) : ℝ) * ((17 : ℝ) / 6) = ((17 : ℝ) / 96) * (2 : ℝ) ^ k := by
      have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ r * 16 := by
        rw [← hrk, pow_add]; norm_num
      push_cast
      linarith
    calc (Erdos148.u r : ℝ) ^ ((17 : ℝ) / 6)
        ≤ (Erdos148.c₀ ^ (2 ^ r : ℕ)) ^ ((17 : ℝ) / 6) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hur (by norm_num)
      _ = Erdos148.c₀ ^ (((2 ^ r : ℕ) : ℝ) * ((17 : ℝ) / 6)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hc0_pos.le]
      _ = Erdos148.c₀ ^ (((17 : ℝ) / 96) * (2 : ℝ) ^ k) := by rw [h2r]
  have hextra : C₄ * Real.exp (3 * (k : ℝ) ^ 2) ≤
      Erdos148.c₀ ^ (((11 : ℝ) / 480) * (2 : ℝ) ^ k) := by
    rw [Real.rpow_def_of_pos hc0_pos]
    have hC₄_eq : C₄ = Real.exp (Real.log C₄) := (Real.exp_log hC₄_pos).symm
    rw [hC₄_eq, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hcube : ((k : ℝ) ^ 3) ≤ (2 : ℝ) ^ k := by exact_mod_cast cube_le_two_pow k hk10
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hk2_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have hαk : max 0 (Real.log C₄) + 3 ≤ α * (k : ℝ) := by
      rwa [div_le_iff₀ hα_pos, mul_comm] at hk_gt
    have h1 : Real.log C₄ + 3 * (k : ℝ) ^ 2 ≤ (max 0 (Real.log C₄) + 3) * (k : ℝ) ^ 2 := by
      have hlog_le : Real.log C₄ ≤ max 0 (Real.log C₄) := le_max_right _ _
      have hmax_nn : 0 ≤ max 0 (Real.log C₄) := le_max_left _ _
      nlinarith
    have h2 : (max 0 (Real.log C₄) + 3) * (k : ℝ) ^ 2 ≤ α * (k : ℝ) ^ 3 := by
      have : (α * (k : ℝ)) * (k : ℝ) ^ 2 = α * (k : ℝ) ^ 3 := by ring
      rw [← this]
      exact mul_le_mul_of_nonneg_right hαk (sq_nonneg _)
    have h3 : α * (k : ℝ) ^ 3 ≤ α * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_left hcube hα_pos.le
    have h4 : α * (2 : ℝ) ^ k = Real.log Erdos148.c₀ * (((11 : ℝ) / 480) * (2 : ℝ) ^ k) := by
      dsimp only [α]; ring
    linarith
  have hcomb_c0 : Erdos148.c₀ ^ (((11 : ℝ) / 480) * (2 : ℝ) ^ k) *
      Erdos148.c₀ ^ (((17 : ℝ) / 96) * (2 : ℝ) ^ k) =
      Erdos148.c₀ ^ ((1 / 5 : ℝ) * (2 : ℝ) ^ k) := by
    rw [← Real.rpow_add hc0_pos]
    congr 1; ring
  calc (Erdos148.F k : ℝ)
      ≤ C₄ * ((k ^ r * Erdos148.u r : ℕ) : ℝ) ^ ((17 : ℝ) / 6) := hF
    _ = C₄ * (((k ^ r : ℕ) : ℝ) ^ ((17 : ℝ) / 6) * (Erdos148.u r : ℝ) ^ ((17 : ℝ) / 6)) := by
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    _ ≤ C₄ * (((k : ℝ) ^ k) ^ ((17 : ℝ) / 6) * (Erdos148.u r : ℝ) ^ ((17 : ℝ) / 6)) := by
        gcongr
    _ ≤ C₄ * (Real.exp (3 * (k : ℝ) ^ 2) * Erdos148.c₀ ^ (((17 : ℝ) / 96) * (2 : ℝ) ^ k)) := by
        gcongr
    _ = (C₄ * Real.exp (3 * (k : ℝ) ^ 2)) * Erdos148.c₀ ^ (((17 : ℝ) / 96) * (2 : ℝ) ^ k) := by
        ring
    _ ≤ Erdos148.c₀ ^ (((11 : ℝ) / 480) * (2 : ℝ) ^ k) *
          Erdos148.c₀ ^ (((17 : ℝ) / 96) * (2 : ℝ) ^ k) := by
        gcongr
    _ = Erdos148.c₀ ^ ((1 / 5 : ℝ) * (2 : ℝ) ^ k) := hcomb_c0

end Erdos148Upper

theorem Erdos148Upper.upper_bound_proved :
    ∃ o : ℕ → ℝ, o =o[Filter.atTop] (1 : ℕ → ℝ) ∧ ∀ᶠ k : ℕ in Filter.atTop,
      (Erdos148.F k : ℝ) ≤ Erdos148.c₀ ^ ((1 / 5 + o k) * 2 ^ k) := by
  refine ⟨0, Asymptotics.isLittleO_zero _ _, ?_⟩
  filter_upwards [Erdos148Upper.upper_bound_eventually] with k hk
  simpa using hk
