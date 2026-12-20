module

public import HellmanCoverConverse.Constants
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# Cut-Loss Identity (`R2'`), Regular Cut Concentration, Block Decomposition, and No-Bypass

Formalizes Sections II–III of the universal non-unichain converse:
- State sorting by likelihood ratio `λᵢ = wᵢᵖ / wᵢᵍ` via `Tuple.sort`
- Cut flux conservation `upFlux = downFlux`, positivity, and the sandwich
  `((1 - p)/(1 - q)) λ_{k+1} Φₖᵍ ≤ Φₖᵖ ≤ (p/q) λₖ Φₖᵍ`
- Canonical cut loss `0 ≤ ℓₖ ≤ 2 E_rand` and telescoping identity `R2'`
- Regular cut symbol concentration and symmetric logarithmic step-drift bounds `≤ δ(p, q)`
- Fiber-based block decomposition `blockId`, block count `B ≤ 3 + 3 D / τ`,
  single-edge mass transfer (Lemma 1), and left-endpoint no-bypass (Lemma 2).
-/

namespace HellmanCoverConverse

set_option maxHeartbeats 400000

/-! ### State-Space Permutation and Likelihood-Ratio Sorting -/

def permMachine {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : DetMachine n) : DetMachine n :=
  fun i b => σ.symm (f (σ i) b)

def permVec {n : ℕ} (σ : Equiv.Perm (Fin n)) (w : Fin n → ℝ) : Fin n → ℝ :=
  fun i => w (σ i)

lemma stepDist_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : DetMachine n)
    (θ : ℝ) (w : Fin n → ℝ) :
    stepDist (permMachine σ f) θ (permVec σ w) = permVec σ (stepDist f θ w) := by
  ext j
  unfold stepDist permMachine permVec
  simp only [Equiv.symm_apply_eq]
  exact Equiv.sum_comp σ (fun x => w x *
    ((if f x true = σ j then θ else 0) + (if f x false = σ j then 1 - θ else 0)))

lemma reach_perm_of_reach {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : DetMachine n)
    {a b : Fin n} (h : Reach f a b) :
    Reach (permMachine σ f) (σ.symm a) (σ.symm b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail mid c _ hstep ih =>
    refine Relation.ReflTransGen.tail ih ?_
    unfold permMachine
    simp only [Equiv.apply_symm_apply]
    rcases hstep with h1 | h0
    · left; rw [h1]
    · right; rw [h0]

lemma isIrreducible_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) {f : DetMachine n}
    (hirr : IsIrreducible f) : IsIrreducible (permMachine σ f) := by
  intro u v
  have h := reach_perm_of_reach σ f (hirr (σ u) (σ v))
  simpa using h

noncomputable def lamVec {n : ℕ} (wp wq : Fin n → ℝ) (i : Fin n) : ℝ :=
  wp i / wq i

noncomputable def sortPerm {n : ℕ} (wp wq : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  Tuple.sort (lamVec wp wq)

lemma monotone_lamVec_perm {n : ℕ} (wp wq : Fin n → ℝ) :
    Monotone (lamVec (permVec (sortPerm wp wq) wp) (permVec (sortPerm wp wq) wq)) :=
  Tuple.monotone_sort (lamVec wp wq)

/-! ### Lemma 1: Edge Mass Transfer -/

lemma edge_mass_lower {n : ℕ} {f : DetMachine n} {θ : ℝ} {w : Fin n → ℝ}
    (hinv : stepDist f θ w = w) (hw : ∀ i, 0 ≤ w i)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    {x y : Fin n} (hedge : f x true = y ∨ f x false = y) :
    min θ (1 - θ) * w x ≤ w y := by
  have hwy : w y = stepDist f θ w y := by rw [hinv]
  rw [hwy]
  unfold stepDist
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ w i * ((if f i true = y then θ else 0) + (if f i false = y then 1 - θ else 0)) := by
    intro i _
    have h1 : 0 ≤ if f i true = y then θ else 0 := by split_ifs <;> linarith
    have h2 : 0 ≤ if f i false = y then 1 - θ else 0 := by split_ifs <;> linarith
    exact mul_nonneg (hw i) (add_nonneg h1 h2)
  have hsingle := Finset.single_le_sum hnonneg (Finset.mem_univ x)
  have hprob : min θ (1 - θ) ≤
      (if f x true = y then θ else 0) + (if f x false = y then 1 - θ else 0) := by
    rcases hedge with ht | hf
    · have h2 : 0 ≤ if f x false = y then 1 - θ else 0 := by split_ifs <;> linarith
      simp only [ht, ↓reduceIte]
      exact le_trans (min_le_left _ _) (by linarith)
    · have h1 : 0 ≤ if f x true = y then θ else 0 := by split_ifs <;> linarith
      simp only [hf, ↓reduceIte]
      exact le_trans (min_le_right _ _) (by linarith)
  calc min θ (1 - θ) * w x
      = w x * min θ (1 - θ) := mul_comm _ _
    _ ≤ w x * ((if f x true = y then θ else 0) + (if f x false = y then 1 - θ else 0)) :=
        mul_le_mul_of_nonneg_left hprob (hw x)
    _ ≤ _ := hsingle

lemma edge_mass_lower_minParam {n : ℕ} {f : DetMachine n} {p q : ℝ}
    {wp wq : Fin n → ℝ} (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hinv_p : stepDist f p wp = wp) (hinv_q : stepDist f q wq = wq)
    (hwp : ∀ i, 0 ≤ wp i) (hwq : ∀ i, 0 ≤ wq i)
    {x y : Fin n} (hedge : f x true = y ∨ f x false = y) :
    minParam p q * wp x ≤ wp y ∧ minParam p q * wq x ≤ wq y := by
  have hp0 : 0 < p := lt_trans hq0 hqp
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (hwp x))
      (edge_mass_lower hinv_p hwp (le_of_lt hp0) (le_of_lt hp1) hedge)
  · exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (hwq x))
      (edge_mass_lower hinv_q hwq (le_of_lt hq0) (by linarith) hedge)

/-! ### Cut Fluxes, Conservation, and Positivity -/

def lowSet (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => i.val ≤ k)

def highSet (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n => k < i.val)

noncomputable def upFlux {n : ℕ} (f : DetMachine n) (θ : ℝ) (w : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ lowSet n k,
    ((if k < (f i true).val then w i * θ else 0) +
     (if k < (f i false).val then w i * (1 - θ) else 0))

noncomputable def downFlux {n : ℕ} (f : DetMachine n) (θ : ℝ) (w : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ highSet n k,
    ((if (f i true).val ≤ k then w i * θ else 0) +
     (if (f i false).val ≤ k then w i * (1 - θ) else 0))

lemma sum_lowSet_ite {n k : ℕ} (u : Fin n) (c : ℝ) :
    (∑ j ∈ lowSet n k, if u = j then c else 0) = if u.val ≤ k then c else 0 := by
  by_cases hu : u.val ≤ k
  · have hmem : u ∈ lowSet n k := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
    simp only [hu, ↓reduceIte]
    rw [Finset.sum_eq_single u]
    · simp
    · intro j _ hju; simp [Ne.symm hju]
    · intro hnot; exact absurd hmem hnot
  · simp only [hu, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro j hj
    have hjk : j.val ≤ k := (Finset.mem_filter.mp hj).2
    have hne : u ≠ j := fun h => hu (h ▸ hjk)
    simp [hne]

lemma upFlux_eq_downFlux {n : ℕ} {f : DetMachine n} {θ : ℝ} {w : Fin n → ℝ}
    (hinv : stepDist f θ w = w) (k : ℕ) :
    upFlux f θ w k = downFlux f θ w k := by
  have hsum : ∑ j ∈ lowSet n k, w j = ∑ j ∈ lowSet n k, stepDist f θ w j :=
    Finset.sum_congr rfl (fun j _ => by rw [hinv])
  unfold stepDist at hsum
  rw [Finset.sum_comm] at hsum
  have hinner : ∀ i : Fin n,
      (∑ j ∈ lowSet n k, w i *
        ((if f i true = j then θ else 0) + (if f i false = j then 1 - θ else 0))) =
      ((if (f i true).val ≤ k then w i * θ else 0) +
       (if (f i false).val ≤ k then w i * (1 - θ) else 0)) := by
    intro i
    have hmul : ∀ j : Fin n,
        w i * ((if f i true = j then θ else 0) + (if f i false = j then 1 - θ else 0)) =
        (if f i true = j then w i * θ else 0) + (if f i false = j then w i * (1 - θ) else 0) := by
      intro j; split_ifs <;> ring
    simp_rw [hmul, Finset.sum_add_distrib, sum_lowSet_ite]
  simp_rw [hinner] at hsum
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i : Fin n => i.val ≤ k)
    (f := fun i : Fin n =>
      (if (f i true).val ≤ k then w i * θ else 0) +
      (if (f i false).val ≤ k then w i * (1 - θ) else 0))).symm
  have hnot_eq : (Finset.univ.filter (fun i : Fin n => ¬ i.val ≤ k)) = highSet n k := by
    ext i; simp [highSet]
  rw [hnot_eq] at hsplit
  change _ = (∑ i ∈ lowSet n k, _) + downFlux f θ w k at hsplit
  rw [hsplit] at hsum
  have hlow_ident : (∑ i ∈ lowSet n k,
      ((if (f i true).val ≤ k then w i * θ else 0) +
       (if (f i false).val ≤ k then w i * (1 - θ) else 0))) + upFlux f θ w k =
      ∑ i ∈ lowSet n k, w i := by
    unfold upFlux
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have h1 : (if (f i true).val ≤ k then w i * θ else 0) +
        (if k < (f i true).val then w i * θ else 0) = w i * θ := by
      by_cases hc : (f i true).val ≤ k
      · have hnc : ¬ k < (f i true).val := by omega
        simp [hc, hnc]
      · have hnc : k < (f i true).val := by omega
        simp [hc, hnc]
    have h0 : (if (f i false).val ≤ k then w i * (1 - θ) else 0) +
        (if k < (f i false).val then w i * (1 - θ) else 0) = w i * (1 - θ) := by
      by_cases hc : (f i false).val ≤ k
      · have hnc : ¬ k < (f i false).val := by omega
        simp [hc, hnc]
      · have hnc : k < (f i false).val := by omega
        simp [hc, hnc]
    linarith
  linarith

lemma exists_cut_crossing {n : ℕ} (f : DetMachine n) (k : ℕ) {u v : Fin n}
    (hreach : Reach f u v) (hu : u.val ≤ k) (hv : k < v.val) :
    ∃ x : Fin n, ∃ b : Bool, x.val ≤ k ∧ k < (f x b).val := by
  induction hreach with
  | refl => omega
  | @tail b_mid c _ hbc ih =>
    by_cases hmid : k < b_mid.val
    · exact ih hmid
    · have hmid_le : b_mid.val ≤ k := by omega
      rcases hbc with htrue | hfalse
      · exact ⟨b_mid, true, hmid_le, htrue ▸ hv⟩
      · exact ⟨b_mid, false, hmid_le, hfalse ▸ hv⟩

lemma upFlux_pos {n : ℕ} {f : DetMachine n} {θ : ℝ} {w : Fin n → ℝ}
    (hirr : IsIrreducible f) (hw : ∀ i, 0 < w i) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {k : ℕ} (hk : k + 1 < n) :
    0 < upFlux f θ w k := by
  have h0_lt : 0 < n := by omega
  obtain ⟨x, b, hxk, hfk⟩ := exists_cut_crossing f k
    (hirr ⟨0, h0_lt⟩ ⟨k + 1, hk⟩) (by simp) (by simp)
  unfold upFlux
  have hmem : x ∈ lowSet n k := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxk⟩
  have hnonneg : ∀ i ∈ lowSet n k,
      0 ≤ (if k < (f i true).val then w i * θ else 0) +
          (if k < (f i false).val then w i * (1 - θ) else 0) := by
    intro i _
    have h1 : 0 ≤ if k < (f i true).val then w i * θ else 0 := by
      split_ifs <;> nlinarith [hw i]
    have h2 : 0 ≤ if k < (f i false).val then w i * (1 - θ) else 0 := by
      split_ifs <;> nlinarith [hw i]
    linarith
  have hsingle := Finset.single_le_sum hnonneg hmem
  have hterm_pos : 0 < (if k < (f x true).val then w x * θ else 0) +
      (if k < (f x false).val then w x * (1 - θ) else 0) := by
    cases b with
    | false =>
      simp only [hfk, ↓reduceIte]
      have h1 : 0 ≤ if k < (f x true).val then w x * θ else 0 := by
        split_ifs <;> nlinarith [hw x]
      nlinarith [hw x]
    | true =>
      simp only [hfk, ↓reduceIte]
      have h2 : 0 ≤ if k < (f x false).val then w x * (1 - θ) else 0 := by
        split_ifs <;> nlinarith [hw x]
      nlinarith [hw x]
  exact lt_of_lt_of_le hterm_pos hsingle

/-! ### Cut-Flux Sandwich and Canonical Cut Loss `R2'` -/

lemma cut_flux_sandwich {n : ℕ} {f : DetMachine n} {p q : ℝ} {wp wq : Fin n → ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hwp : ∀ i, 0 < wp i) (hwq : ∀ i, 0 < wq i)
    (hinv_p : stepDist f p wp = wp) (hinv_q : stepDist f q wq = wq)
    (hsort : Monotone (lamVec wp wq))
    {k : ℕ} (hk : k + 1 < n) :
    ((1 - p) / (1 - q)) * lamVec wp wq ⟨k + 1, hk⟩ * upFlux f q wq k ≤ upFlux f p wp k ∧
      upFlux f p wp k ≤ (p / q) * lamVec wp wq ⟨k, Nat.lt_of_succ_lt hk⟩ * upFlux f q wq k := by
  have h1q : 0 < 1 - q := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hp0 : 0 < p := lt_trans hq0 hqp
  set kFin : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
  set kp1Fin : Fin n := ⟨k + 1, hk⟩
  constructor
  · rw [upFlux_eq_downFlux hinv_q k, upFlux_eq_downFlux hinv_p k]
    unfold downFlux
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hik : kp1Fin ≤ i := by
      have hgt : k < i.val := (Finset.mem_filter.mp hi).2
      change k + 1 ≤ i.val
      omega
    have hlam : lamVec wp wq kp1Fin ≤ lamVec wp wq i := hsort hik
    have hw_ineq : lamVec wp wq kp1Fin * wq i ≤ wp i := by
      unfold lamVec at hlam
      exact (le_div_iff₀ (hwq i)).mp hlam
    have h_true : ((1 - p) / (1 - q)) * lamVec wp wq kp1Fin * (wq i * q) ≤ wp i * p := by
      have hDq : ((1 - p) / (1 - q)) * q ≤ p := by
        rw [div_mul_eq_mul_div, div_le_iff₀ h1q]; nlinarith
      calc ((1 - p) / (1 - q)) * lamVec wp wq kp1Fin * (wq i * q)
          = (lamVec wp wq kp1Fin * wq i) * (((1 - p) / (1 - q)) * q) := by ring
        _ ≤ wp i * p := mul_le_mul hw_ineq hDq (by positivity) (le_of_lt (hwp i))
    have h_false : ((1 - p) / (1 - q)) * lamVec wp wq kp1Fin * (wq i * (1 - q)) ≤
        wp i * (1 - p) := by
      have hD1q : ((1 - p) / (1 - q)) * (1 - q) = 1 - p := div_mul_cancel₀ _ (ne_of_gt h1q)
      calc ((1 - p) / (1 - q)) * lamVec wp wq kp1Fin * (wq i * (1 - q))
          = (lamVec wp wq kp1Fin * wq i) * (((1 - p) / (1 - q)) * (1 - q)) := by ring
        _ = (lamVec wp wq kp1Fin * wq i) * (1 - p) := by rw [hD1q]
        _ ≤ wp i * (1 - p) := mul_le_mul_of_nonneg_right hw_ineq (le_of_lt h1p)
    split_ifs <;> linarith
  · unfold upFlux
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i hi => ?_)
    have hik : i ≤ kFin := by
      change i.val ≤ k
      exact (Finset.mem_filter.mp hi).2
    have hlam : lamVec wp wq i ≤ lamVec wp wq kFin := hsort hik
    have hw_ineq : wp i ≤ lamVec wp wq kFin * wq i := by
      unfold lamVec at hlam
      exact (div_le_iff₀ (hwq i)).mp hlam
    have h_true : wp i * p ≤ (p / q) * lamVec wp wq kFin * (wq i * q) := by
      have hRq : (p / q) * q = p := div_mul_cancel₀ _ (ne_of_gt hq0)
      calc wp i * p ≤ (lamVec wp wq kFin * wq i) * p :=
            mul_le_mul_of_nonneg_right hw_ineq (le_of_lt hp0)
        _ = (lamVec wp wq kFin * wq i) * ((p / q) * q) := by rw [hRq]
        _ = (p / q) * lamVec wp wq kFin * (wq i * q) := by ring
    have h_false : wp i * (1 - p) ≤ (p / q) * lamVec wp wq kFin * (wq i * (1 - q)) := by
      have hR1q : 1 - p ≤ (p / q) * (1 - q) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hq0]; nlinarith
      calc wp i * (1 - p)
          ≤ (lamVec wp wq kFin * wq i) * ((p / q) * (1 - q)) :=
            mul_le_mul hw_ineq hR1q (le_of_lt h1p)
              (mul_nonneg (le_of_lt (div_pos (hwp kFin) (hwq kFin))) (le_of_lt (hwq i)))
        _ = (p / q) * lamVec wp wq kFin * (wq i * (1 - q)) := by ring
    split_ifs <;> linarith

noncomputable def cutLoss {n : ℕ} (p q : ℝ) (wp wq : Fin n → ℝ) (k : ℕ) : ℝ :=
  if hk : k + 1 < n then
    2 * E_rand p q - Real.log (lamVec wp wq ⟨k + 1, hk⟩ / lamVec wp wq ⟨k, Nat.lt_of_succ_lt hk⟩)
  else 0

lemma cutLoss_bounds {n : ℕ} {f : DetMachine n} {p q : ℝ} {wp wq : Fin n → ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hirr : IsIrreducible f)
    (hwp : ∀ i, 0 < wp i) (hwq : ∀ i, 0 < wq i)
    (hinv_p : stepDist f p wp = wp) (hinv_q : stepDist f q wq = wq)
    (hsort : Monotone (lamVec wp wq))
    (k : ℕ) :
    0 ≤ cutLoss p q wp wq k ∧ cutLoss p q wp wq k ≤ 2 * E_rand p q := by
  unfold cutLoss
  by_cases hk : k + 1 < n
  · simp only [hk, ↓reduceDIte]
    have hphi_pos := upFlux_pos hirr hwq hq0 (by linarith) hk
    have hsand := cut_flux_sandwich hq0 hqp hp1 hwp hwq hinv_p hinv_q hsort hk
    have hle_flux : ((1 - p) / (1 - q)) * lamVec wp wq ⟨k + 1, hk⟩ ≤
        (p / q) * lamVec wp wq ⟨k, Nat.lt_of_succ_lt hk⟩ :=
      le_of_mul_le_mul_right (le_trans hsand.1 hsand.2) hphi_pos
    set lk := lamVec wp wq ⟨k, Nat.lt_of_succ_lt hk⟩
    set lkp1 := lamVec wp wq ⟨k + 1, hk⟩
    have hlk_pos : 0 < lk := div_pos (hwp _) (hwq _)
    have hlkp1_pos : 0 < lkp1 := div_pos (hwp _) (hwq _)
    have h1p : 0 < 1 - p := by linarith
    have h1q : 0 < 1 - q := by linarith
    have hD_pos : 0 < (1 - p) / (1 - q) := div_pos h1p h1q
    have hrat_le : lkp1 / lk ≤ gammaParam p q := by
      rw [div_le_iff₀ hlk_pos]
      have h1 : lkp1 ≤ ((p / q) / ((1 - p) / (1 - q))) * lk := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hD_pos]
        linarith
      have hgam_eq : (p / q) / ((1 - p) / (1 - q)) = gammaParam p q := by
        unfold gammaParam
        field_simp [ne_of_gt hq0, ne_of_gt h1q, ne_of_gt h1p]
      rwa [hgam_eq] at h1
    have hlog_le : Real.log (lkp1 / lk) ≤ 2 * E_rand p q := by
      rw [two_mul_E_rand_eq_log_gamma]
      exact Real.log_le_log (div_pos hlkp1_pos hlk_pos) hrat_le
    have hmono : lk ≤ lkp1 := hsort (Fin.mk_le_mk.mpr (Nat.le_succ k))
    have h1_le : 1 ≤ lkp1 / lk := (one_le_div hlk_pos).mpr hmono
    have hlog_nonneg : 0 ≤ Real.log (lkp1 / lk) := Real.log_nonneg h1_le
    constructor <;> linarith
  · simp only [hk, ↓reduceDIte]
    have he := E_rand_pos hq0 hqp hp1
    constructor <;> linarith

lemma cut_loss_telescope {n : ℕ} (p q : ℝ) {wp wq : Fin n → ℝ}
    (hwp : ∀ i, 0 < wp i) (hwq : ∀ i, 0 < wq i)
    {u v : ℕ} (hu : u ≤ v) (hv : v < n) :
    Real.log (lamVec wp wq ⟨v, hv⟩ / lamVec wp wq ⟨u, Nat.lt_of_le_of_lt hu hv⟩) =
      ((v : ℝ) - (u : ℝ)) * (2 * E_rand p q) -
        ∑ k ∈ Finset.Ico u v, cutLoss p q wp wq k := by
  induction v with
  | zero =>
    have hu0 : u = 0 := by omega
    subst hu0
    simp
  | succ m ih =>
    by_cases hum : u ≤ m
    · have hm_lt : m < n := Nat.lt_of_succ_lt hv
      have hprev := ih hum hm_lt
      rw [Finset.sum_Ico_succ_top hum]
      have hcut : cutLoss p q wp wq m =
          2 * E_rand p q - Real.log (lamVec wp wq ⟨m + 1, hv⟩ / lamVec wp wq ⟨m, hm_lt⟩) := by
        unfold cutLoss; simp only [hv, ↓reduceDIte]
      have hlu : 0 < lamVec wp wq ⟨u, Nat.lt_of_le_of_lt hu hv⟩ := div_pos (hwp _) (hwq _)
      have hlm : 0 < lamVec wp wq ⟨m, hm_lt⟩ := div_pos (hwp _) (hwq _)
      have hlmp1 : 0 < lamVec wp wq ⟨m + 1, hv⟩ := div_pos (hwp _) (hwq _)
      have hmul : lamVec wp wq ⟨m + 1, hv⟩ / lamVec wp wq ⟨u, Nat.lt_of_le_of_lt hu hv⟩ =
          (lamVec wp wq ⟨m + 1, hv⟩ / lamVec wp wq ⟨m, hm_lt⟩) *
          (lamVec wp wq ⟨m, hm_lt⟩ / lamVec wp wq ⟨u, Nat.lt_of_le_of_lt hum hm_lt⟩) := by
        field_simp [ne_of_gt hlu, ne_of_gt hlm]
      rw [hmul, Real.log_mul (ne_of_gt (div_pos hlmp1 hlm)) (ne_of_gt (div_pos hlm hlu)),
        hprev, hcut]
      push_cast
      ring
    · have heq : u = m + 1 := by omega
      subst heq
      simp

/-! ### Regular Cuts, Concentration, and Log-Drift Bounds (Modularized) -/

def isRegularCut {n : ℕ} (p q : ℝ) (wp wq : Fin n → ℝ) (k : ℕ) : Prop :=
  1 ≤ k ∧ k + 2 < n ∧
    cutLoss p q wp wq (k - 1) ≤ tau p q ∧
    cutLoss p q wp wq k ≤ tau p q ∧
    cutLoss p q wp wq (k + 1) ≤ tau p q

lemma cutLoss_le_tau_ratio {n : ℕ} {p q : ℝ} {wp wq : Fin n → ℝ}
    (hwp : ∀ i, 0 < wp i) (hwq : ∀ i, 0 < wq i)
    {r : ℕ} (hr : r + 1 < n) (hloss : cutLoss p q wp wq r ≤ tau p q) :
    Real.exp (2 * E_rand p q - tau p q) * lamVec wp wq ⟨r, Nat.lt_of_succ_lt hr⟩ ≤
      lamVec wp wq ⟨r + 1, hr⟩ ∧
    lamVec wp wq ⟨r, Nat.lt_of_succ_lt hr⟩ ≤
      Real.exp (tau p q - 2 * E_rand p q) * lamVec wp wq ⟨r + 1, hr⟩ := by
  unfold cutLoss at hloss
  simp only [hr, ↓reduceDIte] at hloss
  set lr := lamVec wp wq ⟨r, Nat.lt_of_succ_lt hr⟩
  set lrp1 := lamVec wp wq ⟨r + 1, hr⟩
  have hlr : 0 < lr := div_pos (hwp _) (hwq _)
  have hlrp1 : 0 < lrp1 := div_pos (hwp _) (hwq _)
  have hlog_ge : 2 * E_rand p q - tau p q ≤ Real.log (lrp1 / lr) := by linarith
  have hexp_le := Real.exp_le_exp.mpr hlog_ge
  rw [Real.exp_log (div_pos hlrp1 hlr), le_div_iff₀ hlr] at hexp_le
  constructor
  · exact hexp_le
  · have hinv : Real.exp (tau p q - 2 * E_rand p q) *
        Real.exp (2 * E_rand p q - tau p q) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have hmul := mul_le_mul_of_nonneg_left hexp_le
      (le_of_lt (Real.exp_pos (tau p q - 2 * E_rand p q)))
    rw [← mul_assoc, hinv, one_mul] at hmul
    exact hmul

lemma regular_cut_upward {n : ℕ} {f : DetMachine n} {p q : ℝ} {wp wq : Fin n → ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hirr : IsIrreducible f)
    (hwp : ∀ i, 0 < wp i) (hwq : ∀ i, 0 < wq i)
    (hinv_p : stepDist f p wp = wp) (hinv_q : stepDist f q wq = wq)
    (hsort : Monotone (lamVec wp wq))
    {k : ℕ} (hreg : isRegularCut p q wp wq k) :
    let hk : k + 1 < n := by have := hreg.2.1; omega
    let hk0 : k < n := Nat.lt_of_succ_lt hk
    k < (f ⟨k, hk0⟩ true).val ∧
      (f ⟨k, hk0⟩ false).val ≤ k ∧
      (1 - eps1Val p q) * upFlux f q wq k ≤ wq ⟨k, hk0⟩ * q ∧
      wq ⟨k, hk0⟩ * q ≤ upFlux f q wq k ∧
      (3 / 4 : ℝ) * upFlux f q wq k ≤ q * wq ⟨k, hk0⟩ := by
  rcases hreg with ⟨hk_ge1, hk_lt, hkm1_loss, hk_loss, _⟩
  have hk : k + 1 < n := by omega
  have hk0 : k < n := Nat.lt_of_succ_lt hk
  have hkm1_lt : (k - 1) + 1 < n := by omega
  set kFin : Fin n := ⟨k, hk0⟩
  set kp1Fin : Fin n := ⟨k + 1, hk⟩
  set km1Fin : Fin n := ⟨k - 1, Nat.lt_of_succ_lt hkm1_lt⟩
  set g := 2 * E_rand p q
  have hp0 : 0 < p := lt_trans hq0 hqp
  have h1p : 0 < 1 - p := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hR_pos : 0 < p / q := div_pos hp0 hq0
  have hD_pos : 0 < (1 - p) / (1 - q) := div_pos h1p h1q
  have hphi_q_pos : 0 < upFlux f q wq k := upFlux_pos hirr hwq hq0 (by linarith) hk
  have hsand := cut_flux_sandwich hq0 hqp hp1 hwp hwq hinv_p hinv_q hsort hk
  have hexp_g : Real.exp g = gammaParam p q := exp_two_mul_E_rand hq0 hqp hp1
  have hkm1_rat : lamVec wp wq km1Fin ≤ Real.exp (tau p q - g) * lamVec wp wq kFin := by
    have hr := (cutLoss_le_tau_ratio hwp hwq hkm1_lt hkm1_loss).2
    have hfeq : (⟨k - 1 + 1, hkm1_lt⟩ : Fin n) = kFin := by
      ext; dsimp [kFin]; omega
    rwa [hfeq] at hr
  have hk_rat : Real.exp (g - tau p q) * lamVec wp wq kFin ≤ lamVec wp wq kp1Fin :=
    (cutLoss_le_tau_ratio hwp hwq hk hk_loss).1

  have hflux_p_low : (p / q) * lamVec wp wq kFin * Real.exp (-tau p q) * upFlux f q wq k ≤
      upFlux f p wp k := by
    have hDR : ((1 - p) / (1 - q)) * Real.exp (g - tau p q) =
        (p / q) * Real.exp (-tau p q) := by
      have hexp_split : Real.exp (g - tau p q) = Real.exp g * Real.exp (-tau p q) := by
        rw [← Real.exp_add]; ring_nf
      rw [hexp_split, hexp_g]
      unfold gammaParam
      field_simp [ne_of_gt hq0, ne_of_gt h1q, ne_of_gt h1p]
    have hstep : ((1 - p) / (1 - q)) * (Real.exp (g - tau p q) * lamVec wp wq kFin) *
        upFlux f q wq k ≤ ((1 - p) / (1 - q)) * lamVec wp wq kp1Fin * upFlux f q wq k := by
      gcongr
    calc (p / q) * lamVec wp wq kFin * Real.exp (-tau p q) * upFlux f q wq k
        = (((p / q) * Real.exp (-tau p q)) * lamVec wp wq kFin) * upFlux f q wq k := by ring
      _ = (((1 - p) / (1 - q)) * Real.exp (g - tau p q) * lamVec wp wq kFin) *
            upFlux f q wq k := by rw [← hDR]
      _ = ((1 - p) / (1 - q)) * (Real.exp (g - tau p q) * lamVec wp wq kFin) *
            upFlux f q wq k := by ring
      _ ≤ ((1 - p) / (1 - q)) * lamVec wp wq kp1Fin * upFlux f q wq k := hstep
      _ ≤ upFlux f p wp k := hsand.1

  set mainUp_q : ℝ := if k < (f kFin true).val then wq kFin * q else 0
  set restUp_q : ℝ := upFlux f q wq k - mainUp_q
  have htau_pos := tau_pos hq0 hqp hp1
  have hlam_k_pos : 0 < lamVec wp wq kFin := div_pos (hwp _) (hwq _)

  have hup_refined : upFlux f p wp k ≤
      (p / q) * lamVec wp wq kFin * mainUp_q +
      (p / q) * lamVec wp wq kFin * Real.exp (tau p q - g) * restUp_q := by
    have hk_mem : kFin ∈ lowSet n k := Finset.mem_filter.mpr ⟨Finset.mem_univ kFin, le_rfl⟩
    have hsplit_p := (Finset.add_sum_erase (lowSet n k)
      (fun i => (if k < (f i true).val then wp i * p else 0) +
                (if k < (f i false).val then wp i * (1 - p) else 0)) hk_mem).symm
    have hsplit_q := (Finset.add_sum_erase (lowSet n k)
      (fun i => (if k < (f i true).val then wq i * q else 0) +
                (if k < (f i false).val then wq i * (1 - q) else 0)) hk_mem).symm
    change upFlux f p wp k = _ at hsplit_p
    change upFlux f q wq k = _ at hsplit_q
    have hrest_q_eq : restUp_q =
        (if k < (f kFin false).val then wq kFin * (1 - q) else 0) +
        ∑ i ∈ (lowSet n k).erase kFin,
          ((if k < (f i true).val then wq i * q else 0) +
           (if k < (f i false).val then wq i * (1 - q) else 0)) := by
      simp only [restUp_q, mainUp_q]; linarith
    have hk_true_eq : (if k < (f kFin true).val then wp kFin * p else 0) =
        (p / q) * lamVec wp wq kFin * mainUp_q := by
      simp only [mainUp_q, lamVec]
      split_ifs
      · field_simp [ne_of_gt hq0, ne_of_gt (hwq kFin)]
      · ring
    have hk_false_le : (if k < (f kFin false).val then wp kFin * (1 - p) else 0) ≤
        (p / q) * lamVec wp wq kFin * Real.exp (tau p q - g) *
          (if k < (f kFin false).val then wq kFin * (1 - q) else 0) := by
      split_ifs
      · have hexp_neg_g : Real.exp (-g) ≤ Real.exp (tau p q - g) :=
          Real.exp_le_exp.mpr (by linarith)
        have hident : wp kFin * (1 - p) =
            (p / q) * lamVec wp wq kFin * Real.exp (-g) * (wq kFin * (1 - q)) := by
          rw [Real.exp_neg, hexp_g]
          unfold lamVec gammaParam
          field_simp [ne_of_gt hq0, ne_of_gt h1q, ne_of_gt h1p, ne_of_gt hp0,
            ne_of_gt (hwq kFin)]
        rw [hident]
        have hfac0 : 0 ≤ (p / q) * lamVec wp wq kFin :=
          mul_nonneg (le_of_lt hR_pos) (le_of_lt hlam_k_pos)
        have hwq0 : 0 ≤ wq kFin * (1 - q) :=
          mul_nonneg (le_of_lt (hwq kFin)) (le_of_lt h1q)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_neg_g hfac0) hwq0
      · simp
    have herase_le : ∑ i ∈ (lowSet n k).erase kFin,
          ((if k < (f i true).val then wp i * p else 0) +
           (if k < (f i false).val then wp i * (1 - p) else 0)) ≤
        (p / q) * lamVec wp wq kFin * Real.exp (tau p q - g) *
          ∑ i ∈ (lowSet n k).erase kFin,
            ((if k < (f i true).val then wq i * q else 0) +
             (if k < (f i false).val then wq i * (1 - q) else 0)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hi_ne : i ≠ kFin := (Finset.mem_erase.mp hi).1
      have hi_le_k : i.val ≤ k := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
      have hi_le_km1 : i ≤ km1Fin := by
        change i.val ≤ k - 1
        have hne_val : i.val ≠ k := fun h => hi_ne (Fin.ext h)
        omega
      have hlam_i : lamVec wp wq i ≤ Real.exp (tau p q - g) * lamVec wp wq kFin :=
        le_trans (hsort hi_le_km1) hkm1_rat
      have hwi : wp i ≤ Real.exp (tau p q - g) * lamVec wp wq kFin * wq i := by
        unfold lamVec at hlam_i
        exact (div_le_iff₀ (hwq i)).mp hlam_i
      have h_t : wp i * p ≤
          (p / q) * lamVec wp wq kFin * Real.exp (tau p q - g) * (wq i * q) := by
        have hpq : (p / q) * q = p := div_mul_cancel₀ _ (ne_of_gt hq0)
        calc wp i * p ≤ (Real.exp (tau p q - g) * lamVec wp wq kFin * wq i) * p :=
              mul_le_mul_of_nonneg_right hwi (le_of_lt hp0)
          _ = (Real.exp (tau p q - g) * lamVec wp wq kFin * wq i) * ((p / q) * q) := by rw [hpq]
          _ = (p / q) * lamVec wp wq kFin * Real.exp (tau p q - g) * (wq i * q) := by ring
      have h_f : wp i * (1 - p) ≤
          (p / q) * lamVec wp wq kFin * Real.exp (tau p q - g) * (wq i * (1 - q)) := by
        have hR1q : 1 - p ≤ (p / q) * (1 - q) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hq0]; nlinarith
        calc wp i * (1 - p)
            ≤ (Real.exp (tau p q - g) * lamVec wp wq kFin * wq i) * ((p / q) * (1 - q)) :=
              mul_le_mul hwi hR1q (le_of_lt h1p) (by positivity [hwq i])
          _ = (p / q) * lamVec wp wq kFin * Real.exp (tau p q - g) * (wq i * (1 - q)) := by ring
      split_ifs <;> linarith
    rw [hsplit_p, hrest_q_eq]
    linarith

  have htau_le_g : tau p q ≤ g / 16 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hg_pos : 0 < g := by positivity [E_rand_pos hq0 hqp hp1]
  have h1_sub_exp_pos : 0 < 1 - Real.exp (tau p q - g) := by
    have hlt : Real.exp (tau p q - g) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    linarith
  have hrest_up_le : restUp_q ≤ eps1Val p q * upFlux f q wq k := by
    have hcomb := le_trans hflux_p_low hup_refined
    have hfac_pos : 0 < (p / q) * lamVec wp wq kFin := mul_pos hR_pos hlam_k_pos
    have hcomb' : ((p / q) * lamVec wp wq kFin) * (Real.exp (-tau p q) * upFlux f q wq k) ≤
        ((p / q) * lamVec wp wq kFin) * (mainUp_q + Real.exp (tau p q - g) * restUp_q) := by
      linarith
    have hcancel := le_of_mul_le_mul_left hcomb' hfac_pos
    have hsum_q : mainUp_q = upFlux f q wq k - restUp_q := by simp [restUp_q]
    rw [hsum_q] at hcancel
    have hlin : (1 - Real.exp (tau p q - g)) * restUp_q ≤
        (1 - Real.exp (-tau p q)) * upFlux f q wq k := by linarith
    unfold eps1Val
    change restUp_q ≤ ((1 - Real.exp (-tau p q)) / (1 - Real.exp (tau p q - g))) *
      upFlux f q wq k
    rw [div_mul_eq_mul_div, le_div_iff₀ h1_sub_exp_pos]
    linarith

  have hmain_up_ge : (1 - eps1Val p q) * upFlux f q wq k ≤ mainUp_q := by
    have : mainUp_q = upFlux f q wq k - restUp_q := by simp [restUp_q]
    linarith

  have heps_max := max_epsVal_lt hq0 hqp hp1
  have heps1_lt_14 : eps1Val p q < 1 / 4 :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le heps_max (min_le_left _ _))
  have heps1_lt_1q : eps1Val p q < 1 - q :=
    lt_of_le_of_lt (le_max_left _ _)
      (lt_of_lt_of_le heps_max (le_trans (min_le_right _ _) (min_le_right _ _)))

  have hk_true_cross : k < (f kFin true).val := by
    by_contra hnot
    have hm0 : mainUp_q = 0 := by simp [mainUp_q, hnot]
    rw [hm0] at hmain_up_ge
    nlinarith

  have hmain_up_eq : mainUp_q = wq kFin * q := by simp [mainUp_q, hk_true_cross]
  rw [hmain_up_eq] at hmain_up_ge

  have hk_mem : kFin ∈ lowSet n k := Finset.mem_filter.mpr ⟨Finset.mem_univ kFin, le_rfl⟩
  have hlow_nonneg : ∀ i ∈ lowSet n k,
      0 ≤ (if k < (f i true).val then wq i * q else 0) +
          (if k < (f i false).val then wq i * (1 - q) else 0) := by
    intro i _
    have h1 : 0 ≤ if k < (f i true).val then wq i * q else 0 := by
      split_ifs <;> nlinarith [hwq i]
    have h2 : 0 ≤ if k < (f i false).val then wq i * (1 - q) else 0 := by
      split_ifs <;> nlinarith [hwq i]
    linarith
  have hsingle_k := Finset.single_le_sum hlow_nonneg hk_mem
  change _ ≤ upFlux f q wq k at hsingle_k

  have hk_false_stay : (f kFin false).val ≤ k := by
    by_contra hnot
    have hgt : k < (f kFin false).val := by omega
    have hs := hsingle_k
    simp only [hk_true_cross, hgt, ↓reduceIte] at hs
    have hphi_ge_wq : wq kFin ≤ upFlux f q wq k := by linarith
    have h1e : 0 ≤ 1 - eps1Val p q := by linarith
    have hbad : (1 - eps1Val p q) * wq kFin ≤ wq kFin * q :=
      le_trans (mul_le_mul_of_nonneg_left hphi_ge_wq h1e) hmain_up_ge
    have hcancel : 1 - eps1Val p q ≤ q :=
      le_of_mul_le_mul_right (by linarith) (hwq kFin)
    linarith

  have hmain_up_le : wq kFin * q ≤ upFlux f q wq k := by
    have hs := hsingle_k
    simp only [hk_true_cross, ↓reduceIte] at hs
    have h0 : 0 ≤ if k < (f kFin false).val then wq kFin * (1 - q) else 0 := by
      split_ifs
      · exact mul_nonneg (le_of_lt (hwq kFin)) (le_of_lt h1q)
      · exact le_rfl
    linarith

  refine ⟨hk_true_cross, hk_false_stay, hmain_up_ge, hmain_up_le, ?_⟩
  have h34 : (3 / 4 : ℝ) ≤ 1 - eps1Val p q := by linarith
  calc (3 / 4 : ℝ) * upFlux f q wq k
      ≤ (1 - eps1Val p q) * upFlux f q wq k :=
        mul_le_mul_of_nonneg_right h34 (le_of_lt hphi_q_pos)
    _ ≤ wq kFin * q := hmain_up_ge
    _ = q * wq kFin := mul_comm _ _

lemma regular_cut_downward {n : ℕ} {f : DetMachine n} {p q : ℝ} {wp wq : Fin n → ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hirr : IsIrreducible f)
    (hwp : ∀ i, 0 < wp i) (hwq : ∀ i, 0 < wq i)
    (hinv_p : stepDist f p wp = wp) (hinv_q : stepDist f q wq = wq)
    (hsort : Monotone (lamVec wp wq))
    {k : ℕ} (hreg : isRegularCut p q wp wq k) :
    let hk : k + 1 < n := by have := hreg.2.1; omega
    (f ⟨k + 1, hk⟩ false).val ≤ k ∧
      k < (f ⟨k + 1, hk⟩ true).val ∧
      (1 - eps2Val p q) * upFlux f q wq k ≤ wq ⟨k + 1, hk⟩ * (1 - q) ∧
      wq ⟨k + 1, hk⟩ * (1 - q) ≤ upFlux f q wq k := by
  rcases hreg with ⟨_, hk_lt, _, hk_loss, hkp1_loss⟩
  have hk : k + 1 < n := by omega
  have hk0 : k < n := Nat.lt_of_succ_lt hk
  set kFin : Fin n := ⟨k, hk0⟩
  set kp1Fin : Fin n := ⟨k + 1, hk⟩
  set kp2Fin : Fin n := ⟨k + 2, hk_lt⟩
  set g := 2 * E_rand p q
  have hp0 : 0 < p := lt_trans hq0 hqp
  have h1p : 0 < 1 - p := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hD_pos : 0 < (1 - p) / (1 - q) := div_pos h1p h1q
  have hphi_q_pos : 0 < upFlux f q wq k := upFlux_pos hirr hwq hq0 (by linarith) hk
  have hsand := cut_flux_sandwich hq0 hqp hp1 hwp hwq hinv_p hinv_q hsort hk
  have hexp_g : Real.exp g = gammaParam p q := exp_two_mul_E_rand hq0 hqp hp1
  have hk_rat : Real.exp (g - tau p q) * lamVec wp wq kFin ≤ lamVec wp wq kp1Fin :=
    (cutLoss_le_tau_ratio hwp hwq hk hk_loss).1
  have hkp1_rat : Real.exp (g - tau p q) * lamVec wp wq kp1Fin ≤ lamVec wp wq kp2Fin :=
    (cutLoss_le_tau_ratio hwp hwq hk_lt hkp1_loss).1

  have hflux_p_high : upFlux f p wp k ≤
      ((1 - p) / (1 - q)) * lamVec wp wq kp1Fin * Real.exp (tau p q) * upFlux f q wq k := by
    have hRD : p / q = ((1 - p) / (1 - q)) * Real.exp g := by
      rw [hexp_g]
      unfold gammaParam
      field_simp [ne_of_gt hq0, ne_of_gt h1q, ne_of_gt h1p]
    have hle_lam : Real.exp g * lamVec wp wq kFin ≤
        Real.exp (tau p q) * lamVec wp wq kp1Fin := by
      have h1 : Real.exp g = Real.exp (tau p q) * Real.exp (g - tau p q) := by
        rw [← Real.exp_add]; ring_nf
      rw [h1, mul_assoc]
      exact mul_le_mul_of_nonneg_left hk_rat (le_of_lt (Real.exp_pos _))
    have hstep : ((1 - p) / (1 - q)) * (Real.exp g * lamVec wp wq kFin) * upFlux f q wq k ≤
        ((1 - p) / (1 - q)) * (Real.exp (tau p q) * lamVec wp wq kp1Fin) * upFlux f q wq k := by
      gcongr
    calc upFlux f p wp k
        ≤ (p / q) * lamVec wp wq kFin * upFlux f q wq k := hsand.2
      _ = ((1 - p) / (1 - q)) * (Real.exp g * lamVec wp wq kFin) * upFlux f q wq k := by
          rw [hRD]; ring
      _ ≤ ((1 - p) / (1 - q)) * (Real.exp (tau p q) * lamVec wp wq kp1Fin) *
            upFlux f q wq k := hstep
      _ = ((1 - p) / (1 - q)) * lamVec wp wq kp1Fin * Real.exp (tau p q) *
            upFlux f q wq k := by ring

  set mainDn_q : ℝ := if (f kp1Fin false).val ≤ k then wq kp1Fin * (1 - q) else 0
  set restDn_q : ℝ := downFlux f q wq k - mainDn_q
  have htau_pos := tau_pos hq0 hqp hp1
  have hlam_kp1_pos : 0 < lamVec wp wq kp1Fin := div_pos (hwp _) (hwq _)

  have hdn_refined :
      ((1 - p) / (1 - q)) * lamVec wp wq kp1Fin * mainDn_q +
      ((1 - p) / (1 - q)) * lamVec wp wq kp1Fin * Real.exp (g - tau p q) * restDn_q ≤
      downFlux f p wp k := by
    have hkp1_mem : kp1Fin ∈ highSet n k :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ kp1Fin, by simp [kp1Fin]⟩
    have hsplit_p := (Finset.add_sum_erase (highSet n k)
      (fun i => (if (f i true).val ≤ k then wp i * p else 0) +
                (if (f i false).val ≤ k then wp i * (1 - p) else 0)) hkp1_mem).symm
    have hsplit_q := (Finset.add_sum_erase (highSet n k)
      (fun i => (if (f i true).val ≤ k then wq i * q else 0) +
                (if (f i false).val ≤ k then wq i * (1 - q) else 0)) hkp1_mem).symm
    change downFlux f p wp k = _ at hsplit_p
    change downFlux f q wq k = _ at hsplit_q
    have hrest_q_eq : restDn_q =
        (if (f kp1Fin true).val ≤ k then wq kp1Fin * q else 0) +
        ∑ i ∈ (highSet n k).erase kp1Fin,
          ((if (f i true).val ≤ k then wq i * q else 0) +
           (if (f i false).val ≤ k then wq i * (1 - q) else 0)) := by
      simp only [restDn_q, mainDn_q]; linarith
    have hkp1_false_eq : (if (f kp1Fin false).val ≤ k then wp kp1Fin * (1 - p) else 0) =
        ((1 - p) / (1 - q)) * lamVec wp wq kp1Fin * mainDn_q := by
      simp only [mainDn_q, lamVec]
      split_ifs
      · field_simp [ne_of_gt h1q, ne_of_gt (hwq kp1Fin)]
      · ring
    have hkp1_true_ge :
        ((1 - p) / (1 - q)) * lamVec wp wq kp1Fin * Real.exp (g - tau p q) *
          (if (f kp1Fin true).val ≤ k then wq kp1Fin * q else 0) ≤
        (if (f kp1Fin true).val ≤ k then wp kp1Fin * p else 0) := by
      split_ifs
      · have hexp_le : Real.exp (g - tau p q) ≤ Real.exp g :=
          Real.exp_le_exp.mpr (by linarith)
        have hident : wp kp1Fin * p =
            ((1 - p) / (1 - q)) * lamVec wp wq kp1Fin * Real.exp g * (wq kp1Fin * q) := by
          rw [hexp_g]
          unfold lamVec gammaParam
          field_simp [ne_of_gt hq0, ne_of_gt h1q, ne_of_gt h1p, ne_of_gt (hwq kp1Fin)]
        rw [hident]
        have hfac0 : 0 ≤ ((1 - p) / (1 - q)) * lamVec wp wq kp1Fin :=
          mul_nonneg (le_of_lt hD_pos) (le_of_lt hlam_kp1_pos)
        have hwq0 : 0 ≤ wq kp1Fin * q :=
          mul_nonneg (le_of_lt (hwq kp1Fin)) (le_of_lt hq0)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hfac0) hwq0
      · simp
    have herase_ge :
        ((1 - p) / (1 - q)) * lamVec wp wq kp1Fin * Real.exp (g - tau p q) *
          ∑ i ∈ (highSet n k).erase kp1Fin,
            ((if (f i true).val ≤ k then wq i * q else 0) +
             (if (f i false).val ≤ k then wq i * (1 - q) else 0)) ≤
        ∑ i ∈ (highSet n k).erase kp1Fin,
          ((if (f i true).val ≤ k then wp i * p else 0) +
           (if (f i false).val ≤ k then wp i * (1 - p) else 0)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hi_ne : i ≠ kp1Fin := (Finset.mem_erase.mp hi).1
      have hi_gt_k : k < i.val := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
      have hi_ge_kp2 : kp2Fin ≤ i := by
        change k + 2 ≤ i.val
        have hne_val : i.val ≠ k + 1 := fun h => hi_ne (Fin.ext h)
        omega
      have hlam_i : Real.exp (g - tau p q) * lamVec wp wq kp1Fin ≤ lamVec wp wq i :=
        le_trans hkp1_rat (hsort hi_ge_kp2)
      have hwi : Real.exp (g - tau p q) * lamVec wp wq kp1Fin * wq i ≤ wp i := by
        unfold lamVec at hlam_i
        exact (le_div_iff₀ (hwq i)).mp hlam_i
      have h_t : ((1 - p) / (1 - q)) * lamVec wp wq kp1Fin * Real.exp (g - tau p q) *
          (wq i * q) ≤ wp i * p := by
        have hDq : ((1 - p) / (1 - q)) * q ≤ p := by
          rw [div_mul_eq_mul_div, div_le_iff₀ h1q]; nlinarith
        calc ((1 - p) / (1 - q)) * lamVec wp wq kp1Fin * Real.exp (g - tau p q) * (wq i * q)
            = (Real.exp (g - tau p q) * lamVec wp wq kp1Fin * wq i) *
                (((1 - p) / (1 - q)) * q) := by ring
          _ ≤ wp i * p := mul_le_mul hwi hDq (by positivity) (le_of_lt (hwp i))
      have h_f : ((1 - p) / (1 - q)) * lamVec wp wq kp1Fin * Real.exp (g - tau p q) *
          (wq i * (1 - q)) ≤ wp i * (1 - p) := by
        have hD1q : ((1 - p) / (1 - q)) * (1 - q) = 1 - p := div_mul_cancel₀ _ (ne_of_gt h1q)
        calc ((1 - p) / (1 - q)) * lamVec wp wq kp1Fin * Real.exp (g - tau p q) *
              (wq i * (1 - q))
            = (Real.exp (g - tau p q) * lamVec wp wq kp1Fin * wq i) *
                (((1 - p) / (1 - q)) * (1 - q)) := by ring
          _ = (Real.exp (g - tau p q) * lamVec wp wq kp1Fin * wq i) * (1 - p) := by rw [hD1q]
          _ ≤ wp i * (1 - p) := mul_le_mul_of_nonneg_right hwi (le_of_lt h1p)
      split_ifs <;> linarith
    rw [hsplit_p, hrest_q_eq]
    linarith

  have htau_le_g : tau p q ≤ g / 16 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hg_pos : 0 < g := by positivity [E_rand_pos hq0 hqp hp1]
  have hexp_sub_pos : 0 < Real.exp (g - tau p q) - 1 := by
    have hgt1 : 1 < Real.exp (g - tau p q) := by rw [Real.one_lt_exp_iff]; linarith
    linarith
  have hdn_eq_up_q : downFlux f q wq k = upFlux f q wq k := (upFlux_eq_downFlux hinv_q k).symm
  have hdn_eq_up_p : downFlux f p wp k = upFlux f p wp k := (upFlux_eq_downFlux hinv_p k).symm

  have hrest_dn_le : restDn_q ≤ eps2Val p q * upFlux f q wq k := by
    rw [hdn_eq_up_p] at hdn_refined
    have hcomb := le_trans hdn_refined hflux_p_high
    have hfac_pos : 0 < ((1 - p) / (1 - q)) * lamVec wp wq kp1Fin := mul_pos hD_pos hlam_kp1_pos
    have hcomb' : (((1 - p) / (1 - q)) * lamVec wp wq kp1Fin) *
        (mainDn_q + Real.exp (g - tau p q) * restDn_q) ≤
        (((1 - p) / (1 - q)) * lamVec wp wq kp1Fin) *
        (Real.exp (tau p q) * upFlux f q wq k) := by linarith
    have hcancel := le_of_mul_le_mul_left hcomb' hfac_pos
    have hsum_q : mainDn_q = upFlux f q wq k - restDn_q := by
      simp [restDn_q, hdn_eq_up_q]
    rw [hsum_q] at hcancel
    have hlin : (Real.exp (g - tau p q) - 1) * restDn_q ≤
        (Real.exp (tau p q) - 1) * upFlux f q wq k := by linarith
    unfold eps2Val
    change restDn_q ≤ ((Real.exp (tau p q) - 1) / (Real.exp (g - tau p q) - 1)) *
      upFlux f q wq k
    rw [div_mul_eq_mul_div, le_div_iff₀ hexp_sub_pos]
    linarith

  have hmain_dn_ge : (1 - eps2Val p q) * upFlux f q wq k ≤ mainDn_q := by
    have : mainDn_q = upFlux f q wq k - restDn_q := by simp [restDn_q, hdn_eq_up_q]
    linarith

  have heps_max := max_epsVal_lt hq0 hqp hp1
  have heps2_lt_14 : eps2Val p q < 1 / 4 :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le heps_max (min_le_left _ _))
  have heps2_lt_q : eps2Val p q < q :=
    lt_of_le_of_lt (le_max_right _ _)
      (lt_of_lt_of_le heps_max (le_trans (min_le_right _ _) (min_le_left _ _)))

  have hkp1_false_cross : (f kp1Fin false).val ≤ k := by
    by_contra hnot
    have hm0 : mainDn_q = 0 := by simp [mainDn_q, hnot]
    rw [hm0] at hmain_dn_ge
    nlinarith

  have hmain_dn_eq : mainDn_q = wq kp1Fin * (1 - q) := by simp [mainDn_q, hkp1_false_cross]
  rw [hmain_dn_eq] at hmain_dn_ge

  have hkp1_mem : kp1Fin ∈ highSet n k :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ kp1Fin, by simp [kp1Fin]⟩
  have hhigh_nonneg : ∀ i ∈ highSet n k,
      0 ≤ (if (f i true).val ≤ k then wq i * q else 0) +
          (if (f i false).val ≤ k then wq i * (1 - q) else 0) := by
    intro i _
    have h1 : 0 ≤ if (f i true).val ≤ k then wq i * q else 0 := by
      split_ifs <;> nlinarith [hwq i]
    have h2 : 0 ≤ if (f i false).val ≤ k then wq i * (1 - q) else 0 := by
      split_ifs <;> nlinarith [hwq i]
    linarith
  have hsingle_kp1 := Finset.single_le_sum hhigh_nonneg hkp1_mem
  change _ ≤ downFlux f q wq k at hsingle_kp1
  rw [hdn_eq_up_q] at hsingle_kp1

  have hkp1_true_stay : k < (f kp1Fin true).val := by
    by_contra hnot
    have hle : (f kp1Fin true).val ≤ k := by omega
    have hs := hsingle_kp1
    simp only [hle, hkp1_false_cross, ↓reduceIte] at hs
    have hphi_ge_wq : wq kp1Fin ≤ upFlux f q wq k := by linarith
    have h1e : 0 ≤ 1 - eps2Val p q := by linarith
    have hbad : (1 - eps2Val p q) * wq kp1Fin ≤ wq kp1Fin * (1 - q) :=
      le_trans (mul_le_mul_of_nonneg_left hphi_ge_wq h1e) hmain_dn_ge
    have hcancel : 1 - eps2Val p q ≤ 1 - q :=
      le_of_mul_le_mul_right (by linarith) (hwq kp1Fin)
    linarith

  have hmain_dn_le : wq kp1Fin * (1 - q) ≤ upFlux f q wq k := by
    have hs := hsingle_kp1
    simp only [hkp1_false_cross, ↓reduceIte] at hs
    have h0 : 0 ≤ if (f kp1Fin true).val ≤ k then wq kp1Fin * q else 0 := by
      split_ifs
      · exact mul_nonneg (le_of_lt (hwq kp1Fin)) (le_of_lt hq0)
      · exact le_rfl
    linarith

  exact ⟨hkp1_false_cross, hkp1_true_stay, hmain_dn_ge, hmain_dn_le⟩

lemma regular_cut_log_drift {n : ℕ} {f : DetMachine n} {p q : ℝ} {wp wq : Fin n → ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hirr : IsIrreducible f)
    (hwp : ∀ i, 0 < wp i) (hwq : ∀ i, 0 < wq i)
    (hinv_p : stepDist f p wp = wp) (hinv_q : stepDist f q wq = wq)
    (hsort : Monotone (lamVec wp wq))
    {k : ℕ} (hreg : isRegularCut p q wp wq k) :
    let hk : k + 1 < n := by have := hreg.2.1; omega
    let hk0 : k < n := Nat.lt_of_succ_lt hk
    |Real.log (wq ⟨k + 1, hk⟩ / wq ⟨k, hk0⟩) - Real.log (q / (1 - q))| ≤ deltaVal p q ∧
      |Real.log (wp ⟨k + 1, hk⟩ / wp ⟨k, hk0⟩) - Real.log (p / (1 - p))| ≤ deltaVal p q := by
  have hk : k + 1 < n := by have := hreg.2.1; omega
  have hk0 : k < n := Nat.lt_of_succ_lt hk
  set kFin : Fin n := ⟨k, hk0⟩
  set kp1Fin : Fin n := ⟨k + 1, hk⟩
  obtain ⟨_, _, hmain_up_ge, hmain_up_le, _⟩ :=
    regular_cut_upward hq0 hqp hp1 hirr hwp hwq hinv_p hinv_q hsort hreg
  obtain ⟨_, _, hmain_dn_ge, hmain_dn_le⟩ :=
    regular_cut_downward hq0 hqp hp1 hirr hwp hwq hinv_p hinv_q hsort hreg
  have h1q : 0 < 1 - q := by linarith
  have h1p : 0 < 1 - p := by linarith
  have heps_max := max_epsVal_lt hq0 hqp hp1
  have heps1_lt : eps1Val p q < 1 / 4 :=
    lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le heps_max (min_le_left _ _))
  have heps2_lt : eps2Val p q < 1 / 4 :=
    lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le heps_max (min_le_left _ _))
  have h1_eps1_pos : 0 < 1 - eps1Val p q := by linarith
  have h1_eps2_pos : 0 < 1 - eps2Val p q := by linarith

  have hwq_low : (1 - eps2Val p q) * (q / (1 - q)) ≤ wq kp1Fin / wq kFin := by
    rw [le_div_iff₀ (hwq kFin), mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ h1q]
    nlinarith
  have hwq_high : wq kp1Fin / wq kFin ≤ (1 / (1 - eps1Val p q)) * (q / (1 - q)) := by
    rw [div_le_iff₀ (hwq kFin)]
    have h1 : (1 - eps1Val p q) * (wq kp1Fin * (1 - q)) ≤ wq kFin * q := by nlinarith
    have h2 : wq kp1Fin * (1 - q) ≤ (wq kFin * q) / (1 - eps1Val p q) := by
      rw [le_div_iff₀ h1_eps1_pos]; linarith
    have h3 : wq kp1Fin ≤ ((wq kFin * q) / (1 - eps1Val p q)) / (1 - q) := by
      rw [le_div_iff₀ h1q]; exact h2
    convert h3 using 1
    field_simp [ne_of_gt h1_eps1_pos, ne_of_gt h1q]

  have hlog_wq_low := Real.log_le_log (mul_pos h1_eps2_pos (div_pos hq0 h1q)) hwq_low
  rw [Real.log_mul (ne_of_gt h1_eps2_pos) (ne_of_gt (div_pos hq0 h1q))] at hlog_wq_low
  have hlog_wq_high := Real.log_le_log (div_pos (hwq kp1Fin) (hwq kFin)) hwq_high
  rw [Real.log_mul (ne_of_gt (div_pos one_pos h1_eps1_pos)) (ne_of_gt (div_pos hq0 h1q)),
    Real.log_div one_ne_zero (ne_of_gt h1_eps1_pos), Real.log_one, zero_sub] at hlog_wq_high

  have hmax1 : -Real.log (1 - eps1Val p q) ≤
      max (-Real.log (1 - eps1Val p q)) (-Real.log (1 - eps2Val p q)) := le_max_left _ _
  have hmax2 : -Real.log (1 - eps2Val p q) ≤
      max (-Real.log (1 - eps1Val p q)) (-Real.log (1 - eps2Val p q)) := le_max_right _ _
  have htau_pos := tau_pos hq0 hqp hp1

  have hdrift_q : |Real.log (wq kp1Fin / wq kFin) - Real.log (q / (1 - q))| ≤ deltaVal p q := by
    rw [abs_le]; unfold deltaVal; constructor <;> linarith

  have hdrift_p : |Real.log (wp kp1Fin / wp kFin) - Real.log (p / (1 - p))| ≤ deltaVal p q := by
    have hlam_k_pos : 0 < lamVec wp wq kFin := div_pos (hwp _) (hwq _)
    have hlam_kp1_pos : 0 < lamVec wp wq kp1Fin := div_pos (hwp _) (hwq _)
    have hwp_ratio : wp kp1Fin / wp kFin =
        (wq kp1Fin / wq kFin) * (lamVec wp wq kp1Fin / lamVec wp wq kFin) := by
      unfold lamVec
      field_simp [ne_of_gt (hwq kp1Fin), ne_of_gt (hwq kFin), ne_of_gt (hwp kFin)]
    have hlog_wp : Real.log (wp kp1Fin / wp kFin) =
        Real.log (wq kp1Fin / wq kFin) +
        Real.log (lamVec wp wq kp1Fin / lamVec wp wq kFin) := by
      rw [hwp_ratio, Real.log_mul (ne_of_gt (div_pos (hwq _) (hwq _)))
        (ne_of_gt (div_pos hlam_kp1_pos hlam_k_pos))]
    have hlog_p_ident : Real.log (p / (1 - p)) = Real.log (q / (1 - q)) + 2 * E_rand p q := by
      have h1 : p / (1 - p) = (q / (1 - q)) * gammaParam p q := by
        unfold gammaParam
        field_simp [ne_of_gt hq0, ne_of_gt h1q, ne_of_gt h1p]
      rw [h1, Real.log_mul (ne_of_gt (div_pos hq0 h1q))
        (ne_of_gt (gammaParam_pos hq0 hqp hp1)), ← two_mul_E_rand_eq_log_gamma]
    have hloss_bounds := cutLoss_bounds hq0 hqp hp1 hirr hwp hwq hinv_p hinv_q hsort k
    have hk_loss := hreg.2.2.2.1
    unfold cutLoss at hloss_bounds hk_loss
    simp only [hk, ↓reduceDIte] at hloss_bounds hk_loss
    rw [hlog_wp, hlog_p_ident, abs_le]
    unfold deltaVal
    constructor <;> linarith

  exact ⟨hdrift_q, hdrift_p⟩

/-! ### Fiber-Based Block Decomposition, Block Count Bound, and Lemma 2 (No-Bypass) -/

def blockId (reg : ℕ → Bool) (i : ℕ) : ℕ :=
  ∑ k ∈ Finset.range i, if reg k then 0 else 1

lemma blockId_mono (reg : ℕ → Bool) : Monotone (blockId reg) := by
  intro i j hij
  unfold blockId
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
    (fun _ _ _ => by split_ifs <;> omega)

lemma blockId_succ (reg : ℕ → Bool) (k : ℕ) :
    blockId reg (k + 1) = blockId reg k + (if reg k then 0 else 1) := by
  unfold blockId
  rw [Finset.sum_range_succ]

lemma blockId_eq_iff_all_reg (reg : ℕ → Bool) {i j : ℕ} (hij : i ≤ j) :
    blockId reg i = blockId reg j ↔ ∀ k ∈ Finset.Ico i j, reg k = true := by
  induction j with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    simp
  | succ m ih =>
    by_cases him : i ≤ m
    · rw [blockId_succ]
      constructor
      · intro heq k hk
        have hmem := Finset.mem_Ico.mp hk
        have hbm : blockId reg i ≤ blockId reg m := blockId_mono reg him
        have hreg_m : reg m = true := by
          cases hrm : reg m with
          | false => rw [hrm] at heq; simp at heq; omega
          | true => rfl
        have heq_m : blockId reg i = blockId reg m := by
          rw [hreg_m] at heq; simpa using heq
        by_cases hkm : k < m
        · exact (ih him).mp heq_m k (Finset.mem_Ico.mpr ⟨hmem.1, hkm⟩)
        · have hk_eq : k = m := by omega
          subst hk_eq; exact hreg_m
      · intro hall
        have hall_m : ∀ k ∈ Finset.Ico i m, reg k = true := fun k hk =>
          hall k (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1,
            Nat.lt_succ_of_lt (Finset.mem_Ico.mp hk).2⟩)
        have hrm : reg m = true := hall m (Finset.mem_Ico.mpr ⟨him, Nat.lt_succ_self m⟩)
        rw [(ih him).mpr hall_m, hrm]
        simp
    · have heq : i = m + 1 := by omega
      subst heq
      simp

def blockLen (reg : ℕ → Bool) (n b : ℕ) : ℕ :=
  ((Finset.range (n - 1)).filter (fun k => reg k && decide (blockId reg k = b))).card

lemma sum_blockLen_le (reg : ℕ → Bool) (n : ℕ) (S : Finset ℕ) :
    ∑ b ∈ S, blockLen reg n b ≤ n - 1 := by
  unfold blockLen
  have hbi : (∑ b ∈ S, ((Finset.range (n - 1)).filter
      (fun k => reg k && decide (blockId reg k = b))).card) =
      ((Finset.range (n - 1)).filter (fun k => reg k && decide (blockId reg k ∈ S))).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext k
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range, Bool.and_eq_true,
        decide_eq_true_eq]
      constructor
      · rintro ⟨b, hbS, hk_lt, hreg, hbk⟩
        exact ⟨hk_lt, hreg, hbk ▸ hbS⟩
      · rintro ⟨hk_lt, hreg, hmem⟩
        exact ⟨blockId reg k, hmem, hk_lt, hreg, rfl⟩
    · intro b₁ _ b₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hk1 hk2
      exact hne (hk1.2.2.symm.trans hk2.2.2)
  rw [hbi]
  exact le_trans (Finset.card_filter_le _ _) (by simp)

lemma block_span_le_blockLen (reg : ℕ → Bool) {n i j b : ℕ}
    (hij : i ≤ j) (hjn : j < n)
    (hi_b : blockId reg i = b) (hj_b : blockId reg j = b) :
    j - i ≤ blockLen reg n b := by
  have hall := (blockId_eq_iff_all_reg reg hij).mp (hi_b.trans hj_b.symm)
  unfold blockLen
  have hsub : Finset.Ico i j ⊆
      (Finset.range (n - 1)).filter (fun k => reg k && decide (blockId reg k = b)) := by
    intro k hk
    have hmem := Finset.mem_Ico.mp hk
    rw [Finset.mem_filter, Finset.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, hall k hk, ?_⟩
    have hle1 : blockId reg i ≤ blockId reg k := blockId_mono reg hmem.1
    have hle2 : blockId reg k ≤ blockId reg j := blockId_mono reg (le_of_lt hmem.2)
    omega
  simpa using Finset.card_le_card hsub

noncomputable def regCutBool {n : ℕ} (p q : ℝ) (wp wq : Fin n → ℝ) (k : ℕ) : Bool :=
  open Classical in decide (isRegularCut p q wp wq k)

lemma regCutBool_eq_true_iff {n : ℕ} (p q : ℝ) (wp wq : Fin n → ℝ) (k : ℕ) :
    regCutBool p q wp wq k = true ↔ isRegularCut p q wp wq k := by
  classical
  unfold regCutBool
  simp

lemma block_count_bound {n : ℕ} {f : DetMachine n} {p q : ℝ} {wp wq : Fin n → ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hirr : IsIrreducible f)
    (hwp : ∀ i, 0 < wp i) (hwq : ∀ i, 0 < wq i)
    (hinv_p : stepDist f p wp = wp) (hinv_q : stepDist f q wq = wq)
    (hsort : Monotone (lamVec wp wq)) :
    ((blockId (regCutBool p q wp wq) (n - 1) + 1 : ℕ) : ℝ) ≤
      3 + (3 / tau p q) * ∑ k ∈ Finset.range (n - 1), cutLoss p q wp wq k := by
  classical
  set reg := regCutBool p q wp wq
  set Bad := (Finset.range (n - 1)).filter (fun r => tau p q < cutLoss p q wp wq r)
  set NonReg := (Finset.range (n - 1)).filter (fun k => reg k = false)
  have hbid_eq : blockId reg (n - 1) = NonReg.card := by
    unfold blockId
    have : ∀ k : ℕ, (if reg k then 0 else 1) = if reg k = false then 1 else 0 := by
      intro k; cases reg k <;> rfl
    simp_rw [this]
    rw [Finset.sum_boole]
    simp [NonReg]
  have hsub : NonReg ⊆ ({0, n - 2} : Finset ℕ) ∪
      Bad.image (· + 1) ∪ Bad ∪ Bad.image (· - 1) := by
    intro k hk
    have hk_mem := Finset.mem_filter.mp hk
    have hk_lt : k < n - 1 := Finset.mem_range.mp hk_mem.1
    have hnot_reg : ¬ isRegularCut p q wp wq k := by
      intro hr
      have ht : reg k = true := (regCutBool_eq_true_iff p q wp wq k).mpr hr
      rw [ht] at hk_mem; exact Bool.noConfusion hk_mem.2
    by_cases hk0 : k = 0
    · simp [hk0]
    · by_cases hkn2 : k = n - 2
      · simp [hkn2]
      · have hk1 : 1 ≤ k := by omega
        have hk2 : k + 2 < n := by omega
        have hbad_or : tau p q < cutLoss p q wp wq (k - 1) ∨
            tau p q < cutLoss p q wp wq k ∨
            tau p q < cutLoss p q wp wq (k + 1) := by
          by_contra hno
          have h1 : cutLoss p q wp wq (k - 1) ≤ tau p q := le_of_not_gt (fun h => hno (Or.inl h))
          have h2 : cutLoss p q wp wq k ≤ tau p q :=
            le_of_not_gt (fun h => hno (Or.inr (Or.inl h)))
          have h3 : cutLoss p q wp wq (k + 1) ≤ tau p q :=
            le_of_not_gt (fun h => hno (Or.inr (Or.inr h)))
          exact hnot_reg ⟨hk1, hk2, h1, h2, h3⟩
        rcases hbad_or with h1 | h2 | h3
        · have hmem_bad : k - 1 ∈ Bad :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h1⟩
          have hmem_img : k ∈ Bad.image (· + 1) :=
            Finset.mem_image.mpr ⟨k - 1, hmem_bad, by omega⟩
          simp [hmem_img]
        · have hmem_bad : k ∈ Bad :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, h2⟩
          simp [hmem_bad]
        · have hmem_bad : k + 1 ∈ Bad :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h3⟩
          have hmem_img : k ∈ Bad.image (· - 1) :=
            Finset.mem_image.mpr ⟨k + 1, hmem_bad, by omega⟩
          simp [hmem_img]
  have hcard_nonreg : NonReg.card ≤ 2 + 3 * Bad.card := by
    have hc1 := Finset.card_le_card hsub
    have hc2 : (({0, n - 2} : Finset ℕ) ∪ Bad.image (· + 1) ∪ Bad ∪ Bad.image (· - 1)).card ≤
        ({0, n - 2} : Finset ℕ).card + (Bad.image (· + 1)).card + Bad.card +
        (Bad.image (· - 1)).card := by
      calc _ ≤ (({0, n - 2} : Finset ℕ) ∪ Bad.image (· + 1) ∪ Bad).card +
              (Bad.image (· - 1)).card := Finset.card_union_le _ _
        _ ≤ (({0, n - 2} : Finset ℕ) ∪ Bad.image (· + 1)).card + Bad.card +
              (Bad.image (· - 1)).card := by
            have h := Finset.card_union_le (({0, n - 2} : Finset ℕ) ∪ Bad.image (· + 1)) Bad
            omega
        _ ≤ _ := by
            have h := Finset.card_union_le ({0, n - 2} : Finset ℕ) (Bad.image (· + 1))
            omega
    have hpair : ({0, n - 2} : Finset ℕ).card ≤ 2 :=
      le_trans (Finset.card_insert_le _ _) (by simp)
    have himg1 : (Bad.image (· + 1)).card ≤ Bad.card := Finset.card_image_le
    have himg2 : (Bad.image (· - 1)).card ≤ Bad.card := Finset.card_image_le
    omega
  have htau_pos := tau_pos hq0 hqp hp1
  have hmarkov : (Bad.card : ℝ) * tau p q ≤
      ∑ k ∈ Finset.range (n - 1), cutLoss p q wp wq k := by
    have h1 : (Bad.card : ℝ) * tau p q = ∑ _r ∈ Bad, tau p q := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [h1]
    calc ∑ r ∈ Bad, tau p q
        ≤ ∑ r ∈ Bad, cutLoss p q wp wq r :=
          Finset.sum_le_sum (fun r hr => le_of_lt (Finset.mem_filter.mp hr).2)
      _ ≤ ∑ k ∈ Finset.range (n - 1), cutLoss p q wp wq k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun k _ _ => (cutLoss_bounds hq0 hqp hp1 hirr hwp hwq hinv_p hinv_q hsort k).1)
  have hbad_div : (Bad.card : ℝ) ≤
      (∑ k ∈ Finset.range (n - 1), cutLoss p q wp wq k) / tau p q :=
    (le_div_iff₀ htau_pos).mpr hmarkov
  rw [hbid_eq]
  have hcast : ((NonReg.card + 1 : ℕ) : ℝ) ≤ 3 + 3 * (Bad.card : ℝ) := by
    exact_mod_cast (by omega : NonReg.card + 1 ≤ 3 + 3 * Bad.card)
  calc ((NonReg.card + 1 : ℕ) : ℝ)
      ≤ 3 + 3 * (Bad.card : ℝ) := hcast
    _ ≤ 3 + 3 * ((∑ k ∈ Finset.range (n - 1), cutLoss p q wp wq k) / tau p q) := by linarith
    _ = 3 + (3 / tau p q) * ∑ k ∈ Finset.range (n - 1), cutLoss p q wp wq k := by ring

lemma block_no_bypass {n : ℕ} {f : DetMachine n} {p q : ℝ} {wp wq : Fin n → ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hirr : IsIrreducible f)
    (hwp : ∀ i, 0 < wp i) (hwq : ∀ i, 0 < wq i)
    (hinv_p : stepDist f p wp = wp) (hinv_q : stepDist f q wq = wq)
    (hsort : Monotone (lamVec wp wq))
    {u : ℕ} (hreg : isRegularCut p q wp wq u)
    {x y : Fin n} (hxu : x.val < u) (huy : u ≤ y.val)
    (hedge : f x true = y ∨ f x false = y) :
    let hu0 : u < n := Nat.lt_of_succ_lt (by have := hreg.2.1; omega : u + 1 < n)
    minParam p q * wq x ≤ wq ⟨u, hu0⟩ := by
  have hu1 : u + 1 < n := by have := hreg.2.1; omega
  have hu0 : u < n := Nat.lt_of_succ_lt hu1
  set uFin : Fin n := ⟨u, hu0⟩
  by_cases heq : y.val = u
  · have hy_eq : y = uFin := Fin.ext heq
    rw [hy_eq] at hedge
    exact (edge_mass_lower_minParam hq0 hqp hp1 hinv_p hinv_q
      (fun i => le_of_lt (hwp i)) (fun i => le_of_lt (hwq i)) hedge).2
  · have huy_lt : u < y.val := by omega
    obtain ⟨hu_true, hu_false, _, _, h34_flux⟩ :=
      regular_cut_upward hq0 hqp hp1 hirr hwp hwq hinv_p hinv_q hsort hreg
    change u < (f uFin true).val at hu_true
    change (f uFin false).val ≤ u at hu_false
    change (3 / 4 : ℝ) * upFlux f q wq u ≤ q * wq uFin at h34_flux
    have hu_mem : uFin ∈ lowSet n u := Finset.mem_filter.mpr ⟨Finset.mem_univ uFin, le_rfl⟩
    have hx_mem : x ∈ (lowSet n u).erase uFin := by
      refine Finset.mem_erase.mpr ⟨fun h => by rw [h] at hxu; exact Nat.lt_irrefl u hxu, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_of_lt hxu⟩
    have hsplit := (Finset.add_sum_erase (lowSet n u)
      (fun i => (if u < (f i true).val then wq i * q else 0) +
                (if u < (f i false).val then wq i * (1 - q) else 0)) hu_mem).symm
    change upFlux f q wq u = _ at hsplit
    have hu_term : (if u < (f uFin true).val then wq uFin * q else 0) +
        (if u < (f uFin false).val then wq uFin * (1 - q) else 0) = wq uFin * q := by
      have hnf : ¬ u < (f uFin false).val := by omega
      simp [hu_true, hnf]
    have hnonneg : ∀ i ∈ (lowSet n u).erase uFin,
        0 ≤ (if u < (f i true).val then wq i * q else 0) +
            (if u < (f i false).val then wq i * (1 - q) else 0) := by
      intro i _
      have h1 : 0 ≤ if u < (f i true).val then wq i * q else 0 := by
        split_ifs <;> nlinarith [hwq i]
      have h2 : 0 ≤ if u < (f i false).val then wq i * (1 - q) else 0 := by
        split_ifs <;> nlinarith [hwq i, hp1, hqp]
      linarith
    have hsingle := Finset.single_le_sum hnonneg hx_mem
    have hx_term : minParam p q * wq x ≤
        (if u < (f x true).val then wq x * q else 0) +
        (if u < (f x false).val then wq x * (1 - q) else 0) := by
      have hm_q : minParam p q ≤ q := le_trans (min_le_right _ _) (min_le_left _ _)
      have hm_1q : minParam p q ≤ 1 - q := le_trans (min_le_right _ _) (min_le_right _ _)
      rcases hedge with ht | hf
      · rw [ht]; simp only [huy_lt, ↓reduceIte]
        have h2 : 0 ≤ if u < (f x false).val then wq x * (1 - q) else 0 := by
          split_ifs <;> nlinarith [hwq x, hp1, hqp]
        nlinarith [hwq x]
      · rw [hf]; simp only [huy_lt, ↓reduceIte]
        have h1 : 0 ≤ if u < (f x true).val then wq x * q else 0 := by
          split_ifs <;> nlinarith [hwq x]
        nlinarith [hwq x]
    have hflux_ge : wq uFin * q + minParam p q * wq x ≤ upFlux f q wq u := by
      rw [hsplit, hu_term]
      linarith
    have hq_lt1 : q < 1 := lt_trans hqp hp1
    nlinarith [hwq uFin]

end HellmanCoverConverse
