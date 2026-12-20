module

public import HellmanCoverConverse.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

@[expose] public section

/-!
# Explicit Constant Bounds, Symmetries, and BOS-2020 Blind Zones

Proves positivity, `(p, q) ↔ (1 - q, 1 - p)` invariance, and exponential/logarithmic
concentration bounds for `eps0`, `tau`, `eta`, `K_const`, `c0_const`, and `c_star`,
together with machine-checked proofs of the symmetric golden-ratio and one-sided
blind zones of Berg–Ordentlich–Shayevitz (ISIT 2020, Theorem 1).
-/

namespace HellmanCoverConverse

/-- Single-step likelihood-ratio multiplier `γ(p, q) = (p(1 - q)) / (q(1 - p))`. -/
noncomputable def gammaParam (p q : ℝ) : ℝ :=
  (p * (1 - q)) / (q * (1 - p))

/-- Upward cut-concentration residual `ε₁(p, q)`. -/
noncomputable def eps1Val (p q : ℝ) : ℝ :=
  (1 - Real.exp (-tau p q)) / (1 - Real.exp (tau p q - 2 * E_rand p q))

/-- Downward cut-concentration residual `ε₂(p, q)`. -/
noncomputable def eps2Val (p q : ℝ) : ℝ :=
  (Real.exp (tau p q) - 1) / (Real.exp (2 * E_rand p q - tau p q) - 1)

/-- Logarithmic step-drift tolerance `δ(p, q)` on regular good cuts. -/
noncomputable def deltaVal (p q : ℝ) : ℝ :=
  tau p q + max (-Real.log (1 - eps1Val p q)) (-Real.log (1 - eps2Val p q))

lemma gammaParam_gt_one {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    1 < gammaParam p q := by
  unfold gammaParam
  have h1p : 0 < 1 - p := by linarith
  have hden : 0 < q * (1 - p) := mul_pos hq0 h1p
  rw [one_lt_div hden]
  nlinarith

lemma gammaParam_pos {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    0 < gammaParam p q :=
  lt_trans zero_lt_one (gammaParam_gt_one hq0 hqp hp1)

lemma two_mul_E_rand_eq_log_gamma (p q : ℝ) :
    2 * E_rand p q = Real.log (gammaParam p q) := by
  unfold E_rand gammaParam
  ring

lemma exp_two_mul_E_rand {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    Real.exp (2 * E_rand p q) = gammaParam p q := by
  rw [two_mul_E_rand_eq_log_gamma, Real.exp_log (gammaParam_pos hq0 hqp hp1)]

lemma E_rand_pos {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    0 < E_rand p q := by
  unfold E_rand
  have hlog : 0 < Real.log ((p * (1 - q)) / (q * (1 - p))) :=
    Real.log_pos (gammaParam_gt_one hq0 hqp hp1)
  linarith

lemma minParam_pos {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    0 < minParam p q := by
  unfold minParam
  have hp0 : 0 < p := lt_trans hq0 hqp
  have h1p : 0 < 1 - p := by linarith
  have h1q : 0 < 1 - q := by linarith
  exact lt_min (lt_min hp0 h1p) (lt_min hq0 h1q)

lemma minParam_le_half (p q : ℝ) : minParam p q ≤ 1 / 2 := by
  unfold minParam
  have h1 : min p (1 - p) ≤ 1 / 2 := by
    rcases le_total p (1 / 2) with h | h
    · exact le_trans (min_le_left _ _) h
    · exact le_trans (min_le_right _ _) (by linarith)
  exact le_trans (min_le_left _ _) h1

lemma minParam_lt_one (p q : ℝ) : minParam p q < 1 :=
  lt_of_le_of_lt (minParam_le_half p q) (by norm_num)

lemma neg_log_minParam_pos {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    0 < -Real.log (minParam p q) := by
  have hpos := minParam_pos hq0 hqp hp1
  have hlt1 := minParam_lt_one p q
  have hlog : Real.log (minParam p q) < 0 := Real.log_neg hpos hlt1
  linarith

lemma eps0_pos {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    0 < eps0 p q := by
  unfold eps0
  have hm := minParam_pos hq0 hqp hp1
  have he := E_rand_pos hq0 hqp hp1
  refine lt_min (by norm_num) (lt_min (by linarith) (by linarith))

lemma tau_pos {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    0 < tau p q := by
  unfold tau
  have he := E_rand_pos hq0 hqp hp1
  have heps := eps0_pos hq0 hqp hp1
  have hexp : Real.exp (-(3 / 2 : ℝ) * E_rand p q) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hfac : 0 < (1 - Real.exp (-(3 / 2 : ℝ) * E_rand p q)) / 2 := by linarith
  exact lt_min (by norm_num) (lt_min (by linarith) (mul_pos hfac heps))

lemma eta_pos_and_lt_E_rand {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    0 < eta p q ∧ eta p q < E_rand p q := by
  unfold eta
  have he := E_rand_pos hq0 hqp hp1
  have htau := tau_pos hq0 hqp hp1
  have hC := neg_log_minParam_pos hq0 hqp hp1
  have hA : 0 < 3 / tau p q + 1 / (2 * E_rand p q) := by positivity
  have hterm : 0 < 4 * (-Real.log (minParam p q)) * (3 / tau p q + 1 / (2 * E_rand p q)) :=
    by positivity
  have hden : 8 < 8 * (1 + 4 * (-Real.log (minParam p q)) *
      (3 / tau p q + 1 / (2 * E_rand p q))) := by linarith
  have hden_pos : 0 < 8 * (1 + 4 * (-Real.log (minParam p q)) *
      (3 / tau p q + 1 / (2 * E_rand p q))) := by linarith
  constructor
  · exact div_pos (by linarith) hden_pos
  · rw [div_lt_iff₀ hden_pos]
    nlinarith

lemma K_const_pos {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    0 < K_const p q := by
  unfold K_const
  have he := E_rand_pos hq0 hqp hp1
  have htau := tau_pos hq0 hqp hp1
  have hC := neg_log_minParam_pos hq0 hqp hp1
  positivity

lemma c0_const_pos (p q : ℝ) : 0 < c0_const p q := by
  unfold c0_const
  positivity

lemma c0_const_lt_half {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    c0_const p q < 1 / 2 := by
  unfold c0_const
  have hK := K_const_pos hq0 hqp hp1
  have hexp : Real.exp (-K_const p q) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  linarith

lemma c_star_pos (p q : ℝ) : 0 < c_star p q := by
  unfold c_star
  have hc0 := c0_const_pos p q
  exact lt_min hc0 (by positivity)

/-! ### Exact Symmetry under `(p, q) ↦ (1 - q, 1 - p)` -/

lemma E_rand_symm (p q : ℝ) : E_rand (1 - q) (1 - p) = E_rand p q := by
  unfold E_rand
  congr 2
  ring

lemma minParam_symm (p q : ℝ) : minParam (1 - q) (1 - p) = minParam p q := by
  unfold minParam
  have h1 : min (1 - q) (1 - (1 - q)) = min q (1 - q) := by
    rw [sub_sub_cancel, min_comm]
  have h2 : min (1 - p) (1 - (1 - p)) = min p (1 - p) := by
    rw [sub_sub_cancel, min_comm]
  rw [h1, h2, min_comm]

lemma eps0_symm (p q : ℝ) : eps0 (1 - q) (1 - p) = eps0 p q := by
  unfold eps0
  rw [minParam_symm, E_rand_symm]

lemma tau_symm (p q : ℝ) : tau (1 - q) (1 - p) = tau p q := by
  unfold tau
  rw [E_rand_symm, eps0_symm]

lemma eta_symm (p q : ℝ) : eta (1 - q) (1 - p) = eta p q := by
  unfold eta
  rw [E_rand_symm, minParam_symm, tau_symm]

lemma K_const_symm (p q : ℝ) : K_const (1 - q) (1 - p) = K_const p q := by
  unfold K_const
  rw [E_rand_symm, minParam_symm, tau_symm]

lemma c0_const_symm (p q : ℝ) : c0_const (1 - q) (1 - p) = c0_const p q := by
  unfold c0_const
  rw [K_const_symm]

lemma c_star_symm (p q : ℝ) : c_star (1 - q) (1 - p) = c_star p q := by
  unfold c_star
  rw [c0_const_symm, E_rand_symm, eta_symm]

/-! ### Elementary Exponential/Logarithmic Estimates via `Real.add_one_le_exp` -/

lemma one_sub_exp_neg_le {t : ℝ} : 1 - Real.exp (-t) ≤ t := by
  have h := Real.add_one_le_exp (-t)
  linarith

lemma exp_sub_one_le_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    Real.exp t - 1 ≤ 2 * t := by
  have h1 : 1 - t ≤ Real.exp (-t) := by
    have h := Real.add_one_le_exp (-t)
    linarith
  have hpos : 0 < 1 - t := by linarith
  have hmul : (1 - t) * Real.exp t ≤ 1 := by
    calc (1 - t) * Real.exp t
        ≤ Real.exp (-t) * Real.exp t :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt (Real.exp_pos t))
      _ = Real.exp (-t + t) := (Real.exp_add (-t) t).symm
      _ = 1 := by simp
  have hexp_le : Real.exp t ≤ 2 := by nlinarith [Real.exp_pos t]
  nlinarith

lemma neg_log_one_sub_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ 2 * x := by
  have h1x : 0 < 1 - x := by linarith
  have hdiv_le : x / (1 - x) ≤ 2 * x := by
    rw [div_le_iff₀ h1x]
    nlinarith
  have hexp : 1 / (1 - x) ≤ Real.exp (2 * x) := by
    have hident : 1 / (1 - x) = x / (1 - x) + 1 := by
      field_simp [ne_of_gt h1x]
      ring
    rw [hident]
    exact le_trans (Real.add_one_le_exp (x / (1 - x))) (Real.exp_le_exp.mpr hdiv_le)
  have hlog := Real.log_le_log (div_pos one_pos h1x) hexp
  rw [Real.log_div one_ne_zero (ne_of_gt h1x), Real.log_one, zero_sub, Real.log_exp] at hlog
  exact hlog

lemma one_sub_exp_neg_lt_exp_sub_one {y : ℝ} :
    1 - Real.exp (-y) ≤ Real.exp y - 1 := by
  have h1 : Real.exp (-y) * Real.exp y = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hsq : 0 ≤ (Real.exp y - 1) ^ 2 := sq_nonneg _
  have hmul : 0 ≤ Real.exp (-y) * (Real.exp y - 1) ^ 2 :=
    mul_nonneg (le_of_lt (Real.exp_pos (-y))) hsq
  nlinarith

lemma eps1Val_bounds {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    0 ≤ eps1Val p q ∧ eps1Val p q ≤ eps0 p q := by
  unfold eps1Val
  have htau_pos := tau_pos hq0 hqp hp1
  have htau_le_g : tau p q ≤ (2 * E_rand p q) / 16 :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have htau_le_eps : tau p q ≤ ((1 - Real.exp (-(3 / 2 : ℝ) * E_rand p q)) / 2) * eps0 p q :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have he := E_rand_pos hq0 hqp hp1
  have hexp_le : Real.exp (tau p q - 2 * E_rand p q) ≤ Real.exp (-(3 / 2 : ℝ) * E_rand p q) := by
    apply Real.exp_le_exp.mpr
    linarith
  have hexp32_lt : Real.exp (-(3 / 2 : ℝ) * E_rand p q) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have hden_ge : 1 - Real.exp (-(3 / 2 : ℝ) * E_rand p q) ≤
      1 - Real.exp (tau p q - 2 * E_rand p q) := by linarith
  have hden0 : 0 < 1 - Real.exp (-(3 / 2 : ℝ) * E_rand p q) := by linarith
  have hden_pos : 0 < 1 - Real.exp (tau p q - 2 * E_rand p q) := lt_of_lt_of_le hden0 hden_ge
  have hnum_nonneg : 0 ≤ 1 - Real.exp (-tau p q) := by
    have hlt : Real.exp (-tau p q) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    linarith
  constructor
  · exact div_nonneg hnum_nonneg (le_of_lt hden_pos)
  · have hnum_le : 1 - Real.exp (-tau p q) ≤ tau p q := one_sub_exp_neg_le
    rw [div_le_iff₀ hden_pos]
    have h2 : tau p q ≤ (1 - Real.exp (-(3 / 2 : ℝ) * E_rand p q)) * eps0 p q := by
      have heps := eps0_pos hq0 hqp hp1
      nlinarith
    calc 1 - Real.exp (-tau p q)
        ≤ tau p q := hnum_le
      _ ≤ (1 - Real.exp (-(3 / 2 : ℝ) * E_rand p q)) * eps0 p q := h2
      _ ≤ eps0 p q * (1 - Real.exp (tau p q - 2 * E_rand p q)) := by
          nlinarith [eps0_pos hq0 hqp hp1]

lemma eps2Val_bounds {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    0 ≤ eps2Val p q ∧ eps2Val p q ≤ eps0 p q := by
  unfold eps2Val
  have htau_pos := tau_pos hq0 hqp hp1
  have htau_le_half : tau p q ≤ 1 / 2 := min_le_left _ _
  have htau_le_g : tau p q ≤ (2 * E_rand p q) / 16 :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have htau_le_eps : tau p q ≤ ((1 - Real.exp (-(3 / 2 : ℝ) * E_rand p q)) / 2) * eps0 p q :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have he := E_rand_pos hq0 hqp hp1
  have hexp_ge : Real.exp ((3 / 2 : ℝ) * E_rand p q) ≤ Real.exp (2 * E_rand p q - tau p q) := by
    apply Real.exp_le_exp.mpr; linarith
  have hcmp := one_sub_exp_neg_lt_exp_sub_one (y := (3 / 2 : ℝ) * E_rand p q)
  have hneg_eq : -((3 / 2 : ℝ) * E_rand p q) = -(3 / 2 : ℝ) * E_rand p q := by ring
  rw [hneg_eq] at hcmp
  have hexp32_lt : Real.exp (-(3 / 2 : ℝ) * E_rand p q) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have hden0 : 0 < 1 - Real.exp (-(3 / 2 : ℝ) * E_rand p q) := by linarith
  have hden_ge : 1 - Real.exp (-(3 / 2 : ℝ) * E_rand p q) ≤
      Real.exp (2 * E_rand p q - tau p q) - 1 := by linarith
  have hden_pos : 0 < Real.exp (2 * E_rand p q - tau p q) - 1 := lt_of_lt_of_le hden0 hden_ge
  have hnum_nonneg : 0 ≤ Real.exp (tau p q) - 1 := by
    have h1 : 1 ≤ Real.exp (tau p q) := by rw [Real.one_le_exp_iff]; linarith
    linarith
  constructor
  · exact div_nonneg hnum_nonneg (le_of_lt hden_pos)
  · have hnum_le : Real.exp (tau p q) - 1 ≤ 2 * tau p q :=
      exp_sub_one_le_two_mul (le_of_lt htau_pos) htau_le_half
    rw [div_le_iff₀ hden_pos]
    calc Real.exp (tau p q) - 1
        ≤ 2 * tau p q := hnum_le
      _ ≤ (1 - Real.exp (-(3 / 2 : ℝ) * E_rand p q)) * eps0 p q := by linarith
      _ ≤ eps0 p q * (Real.exp (2 * E_rand p q - tau p q) - 1) := by
          nlinarith [eps0_pos hq0 hqp hp1]

lemma max_epsVal_lt {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    max (eps1Val p q) (eps2Val p q) < min (1 / 4 : ℝ) (min q (1 - q)) := by
  have h1 := (eps1Val_bounds hq0 hqp hp1).2
  have h2 := (eps2Val_bounds hq0 hqp hp1).2
  have hmax : max (eps1Val p q) (eps2Val p q) ≤ eps0 p q := max_le h1 h2
  have heps_15 : eps0 p q ≤ 1 / 5 := min_le_left _ _
  have heps_m : eps0 p q ≤ minParam p q / 2 :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hm_pos := minParam_pos hq0 hqp hp1
  have hm_le_q : minParam p q ≤ min q (1 - q) := min_le_right _ _
  refine lt_of_le_of_lt hmax (lt_min ?_ ?_)
  · linarith
  · linarith

lemma deltaVal_bounds {p q : ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    0 ≤ deltaVal p q ∧ deltaVal p q ≤ (2 * E_rand p q) / 8 := by
  unfold deltaVal
  have h1 := eps1Val_bounds hq0 hqp hp1
  have h2 := eps2Val_bounds hq0 hqp hp1
  have heps_15 : eps0 p q ≤ 1 / 5 := min_le_left _ _
  have heps_g : eps0 p q ≤ (2 * E_rand p q) / 32 :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have htau_pos := tau_pos hq0 hqp hp1
  have htau_g : tau p q ≤ (2 * E_rand p q) / 16 :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have he1_half : eps1Val p q ≤ 1 / 2 := le_trans h1.2 (le_trans heps_15 (by norm_num))
  have he2_half : eps2Val p q ≤ 1 / 2 := le_trans h2.2 (le_trans heps_15 (by norm_num))
  have hlog1_nonneg : 0 ≤ -Real.log (1 - eps1Val p q) := by
    have hle1 : 1 - eps1Val p q ≤ 1 := by linarith
    have hpos1 : 0 < 1 - eps1Val p q := by linarith
    have hl := Real.log_nonpos (le_of_lt hpos1) hle1
    linarith
  have hlog1_le : -Real.log (1 - eps1Val p q) ≤ 2 * eps1Val p q :=
    neg_log_one_sub_le_two_mul h1.1 he1_half
  have hlog2_le : -Real.log (1 - eps2Val p q) ≤ 2 * eps2Val p q :=
    neg_log_one_sub_le_two_mul h2.1 he2_half
  constructor
  · have hmax0 : 0 ≤ max (-Real.log (1 - eps1Val p q)) (-Real.log (1 - eps2Val p q)) :=
      le_trans hlog1_nonneg (le_max_left _ _)
    linarith
  · have hmax_le : max (-Real.log (1 - eps1Val p q)) (-Real.log (1 - eps2Val p q)) ≤
        2 * eps0 p q := by
      refine max_le ?_ ?_
      · linarith [h1.2]
      · linarith [h2.2]
    linarith

/-! ### Machine-Checked BOS-2020 Blind-Zone Theorems -/

/-- Across the symmetric golden-ratio regime `q ∈ [(3 - √5)/2, 1/2)` with `p = 1 - q`,
the Berg–Ordentlich–Shayevitz (ISIT 2020) upper bound `d_BOS(1 - q, q)` lies at or above
the randomized exponent `E_rand(1 - q, q)`, whereas `E_rand(1 - q, q) - η(1 - q, q)`
strictly separates deterministic from randomized finite memory everywhere. -/
theorem bos_golden_ratio_blind_zone_proof (q : ℝ)
    (hq_low : (3 - Real.sqrt 5) / 2 ≤ q) (hq_high : q < 1 / 2) :
    E_rand (1 - q) q ≤ d_BOS (1 - q) q ∧
      E_rand (1 - q) q - eta (1 - q) q < E_rand (1 - q) q := by
  have hsqrt5_lt3 : Real.sqrt 5 < 3 := by
    have h9 : (3 : ℝ) = Real.sqrt 9 := by norm_num
    rw [h9]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hq0 : 0 < q := by linarith
  have hqp : q < 1 - q := by linarith
  have hp1 : 1 - q < 1 := by linarith
  constructor
  · have h3_2q : 3 - 2 * q ≤ Real.sqrt 5 := by linarith
    have h3_2q_pos : 0 ≤ 3 - 2 * q := by linarith
    have hsq : (3 - 2 * q) ^ 2 ≤ (Real.sqrt 5) ^ 2 :=
      pow_le_pow_left₀ h3_2q_pos h3_2q 2
    rw [Real.sq_sqrt (by norm_num)] at hsq
    have hpoly : (1 - q) ^ 2 ≤ q := by nlinarith
    have hrat_le : (1 - q) ^ 2 / q ^ 2 ≤ 1 / q := by
      have hq2 : 0 < q ^ 2 := sq_pos_of_pos hq0
      rw [div_le_div_iff₀ hq2 hq0]
      nlinarith
    have hrat_pos : 0 < (1 - q) ^ 2 / q ^ 2 :=
      div_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos hq0)
    have hlog := Real.log_le_log hrat_pos hrat_le
    rw [Real.log_div one_ne_zero (ne_of_gt hq0), Real.log_one, zero_sub] at hlog
    have hmin1 : min (1 - q) (1 - (1 - q)) = q := by
      rw [sub_sub_cancel, min_eq_right (le_of_lt hqp)]
    have hmin2 : min q (1 - q) = q := min_eq_left (le_of_lt hqp)
    have hlogq_neg : Real.log q < 0 := Real.log_neg hq0 (by linarith)
    have hd : d_BOS (1 - q) q = -(1 / 2 : ℝ) * Real.log q := by
      unfold d_BOS
      rw [hmin1, hmin2]
      have hne : Real.log q ≠ 0 := ne_of_lt hlogq_neg
      field_simp [hne]
      ring
    have he : E_rand (1 - q) q = (1 / 2 : ℝ) * Real.log ((1 - q) ^ 2 / q ^ 2) := by
      unfold E_rand
      congr 2
      ring
    rw [he, hd]
    linarith
  · have heta := (eta_pos_and_lt_E_rand hq0 hqp hp1).1
    linarith

/-- Throughout both one-sided regimes (`1/2 ≤ q < p < 1` and `0 < q < p ≤ 1/2`),
`d_BOS(p, q)` is uniformly bounded below by `(1/2) ln 2`, hence fails to beat `E_rand(p, q)`
whenever `E_rand(p, q) ≤ (1/2) ln 2` (around the entire diagonal `p ≈ q`). -/
theorem bos_onesided_floor_proof (p q : ℝ)
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hside : 1 / 2 ≤ q ∨ p ≤ 1 / 2) :
    (1 / 2 : ℝ) * Real.log 2 ≤ d_BOS p q := by
  have hp0 : 0 < p := lt_trans hq0 hqp
  have h1p : 0 < 1 - p := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hminp_pos : 0 < min p (1 - p) := lt_min hp0 h1p
  have hminq_pos : 0 < min q (1 - q) := lt_min hq0 h1q
  have hminp_half : min p (1 - p) ≤ 1 / 2 := by
    rcases hside with h | h
    · exact le_trans (min_le_right _ _) (by linarith)
    · exact le_trans (min_le_left _ _) h
  have hminq_half : min q (1 - q) ≤ 1 / 2 := by
    rcases hside with h | h
    · exact le_trans (min_le_right _ _) (by linarith)
    · exact le_trans (min_le_left _ _) (by linarith)
  set xp := -Real.log (min p (1 - p))
  set xq := -Real.log (min q (1 - q))
  have hlog_half : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
    rw [one_div, Real.log_inv]
  have hxp_ge : Real.log 2 ≤ xp := by
    have hl := Real.log_le_log hminp_pos hminp_half
    rw [hlog_half] at hl
    linarith
  have hxq_ge : Real.log 2 ≤ xq := by
    have hl := Real.log_le_log hminq_pos hminq_half
    rw [hlog_half] at hl
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum_pos : 0 < xp + xq := by linarith
  have hd_eq : d_BOS p q = (xp * xq) / (xp + xq) := by
    unfold d_BOS
    have h1 : Real.log (min p (1 - p)) = -xp := by simp [xp]
    have h2 : Real.log (min q (1 - q)) = -xq := by simp [xq]
    rw [h1, h2]
    have hne : -xp + -xq ≠ 0 := by linarith
    field_simp [hne]
    ring
  rw [hd_eq, le_div_iff₀ hsum_pos]
  nlinarith

end HellmanCoverConverse
