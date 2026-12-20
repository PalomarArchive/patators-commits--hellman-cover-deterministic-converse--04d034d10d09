module

public import HellmanCoverConverse.CutLoss

@[expose] public section

/-!
# Core Finite-Size Converse Bound for Irreducible and Two-Absorber Deterministic Machines

Formalizes Sections IV–VIII of the universal non-unichain converse:
- Balanced logarithmic potential `Ψᵢ = ρ ln wᵢᵖ + (1 - ρ) ln wᵢᵍ` with exact drift
  cancellation on good blocks (`0 < q < 1/2 < p < 1`) and global block transport
- First-crossing marked-block walk transport (`1/2 ≤ q < p < 1`)
- Bit-flip symmetry `(p, q) ↦ (1 - q, 1 - p)` covering `0 < q < p ≤ 1/2`
- Unified core inequality `(33)`:
  `(c₀(p, q) / N) * exp (-(E_rand(p, q) - η(p, q)) * N) ≤ P`
  for both irreducible stationary machines and two-absorber Green-reset machines.
-/

namespace HellmanCoverConverse

set_option maxHeartbeats 400000

/-! ### Graph Exit Helper -/

lemma exists_pred_exit {n : ℕ} (f : DetMachine n) (P : Fin n → Prop)
    {u v : Fin n} (hreach : Reach f u v) (hu : P u) (hv : ¬ P v) :
    ∃ x y : Fin n, P x ∧ ¬ P y ∧ (f x true = y ∨ f x false = y) := by
  induction hreach with
  | refl => exact absurd hu hv
  | @tail mid c _ hstep ih =>
    by_cases hmid : P mid
    · exact ⟨mid, c, hmid, hv, hstep⟩
    · exact ih hmid

/-! ### Section IV: Balanced Log-Potential Transport (`0 < q < 1/2 < p < 1`) -/

noncomputable def rhoParam (p q : ℝ) : ℝ :=
  Real.log ((1 - q) / q) / (2 * E_rand p q)

lemma rhoParam_props {p q : ℝ} (hq0 : 0 < q) (hq_half : q < 1 / 2)
    (hp_half : 1 / 2 < p) (hp1 : p < 1) :
    0 < rhoParam p q ∧ rhoParam p q < 1 ∧
      1 - rhoParam p q = Real.log (p / (1 - p)) / (2 * E_rand p q) ∧
      rhoParam p q * Real.log (p / (1 - p)) +
        (1 - rhoParam p q) * Real.log (q / (1 - q)) = 0 := by
  have hqp : q < p := lt_trans hq_half hp_half
  have h1q : 0 < 1 - q := by linarith
  have h1p : 0 < 1 - p := by linarith
  have ha_gt1 : 1 < (1 - q) / q := (one_lt_div hq0).mpr (by linarith)
  have hb_gt1 : 1 < p / (1 - p) := (one_lt_div h1p).mpr (by linarith)
  have ha_pos : 0 < Real.log ((1 - q) / q) := Real.log_pos ha_gt1
  have hb_pos : 0 < Real.log (p / (1 - p)) := Real.log_pos hb_gt1
  have hg_sum : 2 * E_rand p q = Real.log ((1 - q) / q) + Real.log (p / (1 - p)) := by
    rw [two_mul_E_rand_eq_log_gamma]
    have hprod : gammaParam p q = ((1 - q) / q) * (p / (1 - p)) := by
      unfold gammaParam
      field_simp [ne_of_gt hq0, ne_of_gt h1p]
    rw [hprod, Real.log_mul (ne_of_gt (lt_trans zero_lt_one ha_gt1))
      (ne_of_gt (lt_trans zero_lt_one hb_gt1))]
  have hg_pos : 0 < 2 * E_rand p q := by linarith
  have hrho_pos : 0 < rhoParam p q := div_pos ha_pos hg_pos
  have hrho_lt1 : rhoParam p q < 1 := by
    unfold rhoParam; rw [div_lt_one hg_pos]; linarith
  have h1_sub : 1 - rhoParam p q = Real.log (p / (1 - p)) / (2 * E_rand p q) := by
    unfold rhoParam
    rw [one_sub_div (ne_of_gt hg_pos), hg_sum]
    ring
  have hlog_inv : Real.log (q / (1 - q)) = -Real.log ((1 - q) / q) := by
    rw [Real.log_div (ne_of_gt hq0) (ne_of_gt h1q),
      Real.log_div (ne_of_gt h1q) (ne_of_gt hq0)]
    ring
  refine ⟨hrho_pos, hrho_lt1, h1_sub, ?_⟩
  rw [h1_sub, hlog_inv]
  unfold rhoParam
  field_simp [ne_of_gt hg_pos]
  ring

noncomputable def psiVec {n : ℕ} (p q : ℝ) (wp wq : Fin n → ℝ) (i : Fin n) : ℝ :=
  rhoParam p q * Real.log (wp i) + (1 - rhoParam p q) * Real.log (wq i)

lemma psiVec_reg_step {n : ℕ} {f : DetMachine n} {p q : ℝ} {wp wq : Fin n → ℝ}
    (hq0 : 0 < q) (hq_half : q < 1 / 2) (hp_half : 1 / 2 < p) (hp1 : p < 1)
    (hirr : IsIrreducible f)
    (hwp : ∀ i, 0 < wp i) (hwq : ∀ i, 0 < wq i)
    (hinv_p : stepDist f p wp = wp) (hinv_q : stepDist f q wq = wq)
    (hsort : Monotone (lamVec wp wq))
    {k : ℕ} (hreg : isRegularCut p q wp wq k) :
    let hk : k + 1 < n := by have := hreg.2.1; omega
    let hk0 : k < n := Nat.lt_of_succ_lt hk
    |psiVec p q wp wq ⟨k + 1, hk⟩ - psiVec p q wp wq ⟨k, hk0⟩| ≤ deltaVal p q := by
  dsimp only
  have hqp : q < p := lt_trans hq_half hp_half
  have hk : k + 1 < n := by have := hreg.2.1; omega
  have hk0 : k < n := Nat.lt_of_succ_lt hk
  obtain ⟨hrho0, hrho1, _, hcancel⟩ := rhoParam_props hq0 hq_half hp_half hp1
  obtain ⟨hdrift_q, hdrift_p⟩ :=
    regular_cut_log_drift hq0 hqp hp1 hirr hwp hwq hinv_p hinv_q hsort hreg
  set kFin : Fin n := ⟨k, hk0⟩
  set kp1Fin : Fin n := ⟨k + 1, hk⟩
  change |Real.log (wq kp1Fin / wq kFin) - Real.log (q / (1 - q))| ≤ deltaVal p q at hdrift_q
  change |Real.log (wp kp1Fin / wp kFin) - Real.log (p / (1 - p))| ≤ deltaVal p q at hdrift_p
  have hlog_p : Real.log (wp kp1Fin) - Real.log (wp kFin) = Real.log (wp kp1Fin / wp kFin) :=
    (Real.log_div (ne_of_gt (hwp kp1Fin)) (ne_of_gt (hwp kFin))).symm
  have hlog_q : Real.log (wq kp1Fin) - Real.log (wq kFin) = Real.log (wq kp1Fin / wq kFin) :=
    (Real.log_div (ne_of_gt (hwq kp1Fin)) (ne_of_gt (hwq kFin))).symm
  have hdiff : psiVec p q wp wq kp1Fin - psiVec p q wp wq kFin =
      rhoParam p q * (Real.log (wp kp1Fin / wp kFin) - Real.log (p / (1 - p))) +
      (1 - rhoParam p q) * (Real.log (wq kp1Fin / wq kFin) - Real.log (q / (1 - q))) := by
    unfold psiVec
    have : rhoParam p q * Real.log (wp kp1Fin) + (1 - rhoParam p q) * Real.log (wq kp1Fin) -
        (rhoParam p q * Real.log (wp kFin) + (1 - rhoParam p q) * Real.log (wq kFin)) =
        rhoParam p q * (Real.log (wp kp1Fin) - Real.log (wp kFin)) +
        (1 - rhoParam p q) * (Real.log (wq kp1Fin) - Real.log (wq kFin)) := by ring
    rw [this, hlog_p, hlog_q]
    linarith
  change |psiVec p q wp wq kp1Fin - psiVec p q wp wq kFin| ≤ deltaVal p q
  rw [hdiff]
  calc |rhoParam p q * (Real.log (wp kp1Fin / wp kFin) - Real.log (p / (1 - p))) +
          (1 - rhoParam p q) * (Real.log (wq kp1Fin / wq kFin) - Real.log (q / (1 - q)))|
      ≤ |rhoParam p q * (Real.log (wp kp1Fin / wp kFin) - Real.log (p / (1 - p)))| +
          |(1 - rhoParam p q) * (Real.log (wq kp1Fin / wq kFin) - Real.log (q / (1 - q)))| :=
        abs_add_le _ _
    _ = rhoParam p q * |Real.log (wp kp1Fin / wp kFin) - Real.log (p / (1 - p))| +
          (1 - rhoParam p q) * |Real.log (wq kp1Fin / wq kFin) - Real.log (q / (1 - q))| := by
        have ha1 : |rhoParam p q| = rhoParam p q := abs_of_pos hrho0
        have ha2 : |1 - rhoParam p q| = 1 - rhoParam p q := abs_of_pos (by linarith)
        rw [abs_mul, abs_mul, ha1, ha2]
    _ ≤ rhoParam p q * deltaVal p q + (1 - rhoParam p q) * deltaVal p q := by
        have h1 := mul_le_mul_of_nonneg_left hdrift_p (le_of_lt hrho0)
        have h2 := mul_le_mul_of_nonneg_left hdrift_q (by linarith : 0 ≤ 1 - rhoParam p q)
        linarith
    _ = deltaVal p q := by ring

lemma psiVec_ordered_block {n : ℕ} {f : DetMachine n} {p q : ℝ} {wp wq : Fin n → ℝ}
    (hq0 : 0 < q) (hq_half : q < 1 / 2) (hp_half : 1 / 2 < p) (hp1 : p < 1)
    (hirr : IsIrreducible f)
    (hwp : ∀ i, 0 < wp i) (hwq : ∀ i, 0 < wq i)
    (hinv_p : stepDist f p wp = wp) (hinv_q : stepDist f q wq = wq)
    (hsort : Monotone (lamVec wp wq))
    {u v : ℕ} (huv : u ≤ v) (hvn : v < n)
    (hblk : blockId (regCutBool p q wp wq) u = blockId (regCutBool p q wp wq) v) :
    |psiVec p q wp wq ⟨v, hvn⟩ - psiVec p q wp wq ⟨u, Nat.lt_of_le_of_lt huv hvn⟩| ≤
      ((v - u : ℕ) : ℝ) * deltaVal p q := by
  induction v with
  | zero =>
    have hu0 : u = 0 := by omega
    subst hu0; simp
  | succ m ih =>
    by_cases hum : u ≤ m
    · have hm_lt : m < n := Nat.lt_of_succ_lt hvn
      have hall := (blockId_eq_iff_all_reg (regCutBool p q wp wq) huv).mp hblk
      have hall_m : ∀ k ∈ Finset.Ico u m, regCutBool p q wp wq k = true := fun k hk =>
        hall k (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1,
          Nat.lt_succ_of_lt (Finset.mem_Ico.mp hk).2⟩)
      have hblk_m := (blockId_eq_iff_all_reg (regCutBool p q wp wq) hum).mpr hall_m
      have hprev := ih hum hm_lt hblk_m
      have hreg_m : isRegularCut p q wp wq m :=
        (regCutBool_eq_true_iff p q wp wq m).mp
          (hall m (Finset.mem_Ico.mpr ⟨hum, Nat.lt_succ_self m⟩))
      have hstep := psiVec_reg_step hq0 hq_half hp_half hp1 hirr hwp hwq hinv_p hinv_q
        hsort hreg_m
      have hdecomp : psiVec p q wp wq ⟨m + 1, hvn⟩ -
          psiVec p q wp wq ⟨u, Nat.lt_of_le_of_lt huv hvn⟩ =
          (psiVec p q wp wq ⟨m + 1, hvn⟩ - psiVec p q wp wq ⟨m, hm_lt⟩) +
          (psiVec p q wp wq ⟨m, hm_lt⟩ - psiVec p q wp wq ⟨u, Nat.lt_of_le_of_lt hum hm_lt⟩) := by
        ring
      have hnat : ((m + 1 - u : ℕ) : ℝ) = ((m - u : ℕ) : ℝ) + 1 := by
        have : m + 1 - u = (m - u) + 1 := by omega
        rw [this]; push_cast; ring
      rw [hdecomp, hnat]
      calc |_ + _| ≤ |psiVec p q wp wq ⟨m + 1, hvn⟩ - psiVec p q wp wq ⟨m, hm_lt⟩| +
              |psiVec p q wp wq ⟨m, hm_lt⟩ -
                psiVec p q wp wq ⟨u, Nat.lt_of_le_of_lt hum hm_lt⟩| := abs_add_le _ _
        _ ≤ deltaVal p q + ((m - u : ℕ) : ℝ) * deltaVal p q := add_le_add hstep hprev
        _ = (((m - u : ℕ) : ℝ) + 1) * deltaVal p q := by ring
    · have heq : u = m + 1 := by omega
      subst heq; simp

lemma psiVec_same_block {n : ℕ} {f : DetMachine n} {p q : ℝ} {wp wq : Fin n → ℝ}
    (hq0 : 0 < q) (hq_half : q < 1 / 2) (hp_half : 1 / 2 < p) (hp1 : p < 1)
    (hirr : IsIrreducible f)
    (hwp : ∀ i, 0 < wp i) (hwq : ∀ i, 0 < wq i)
    (hinv_p : stepDist f p wp = wp) (hinv_q : stepDist f q wq = wq)
    (hsort : Monotone (lamVec wp wq))
    {i j : Fin n} {b : ℕ}
    (hi : blockId (regCutBool p q wp wq) i.val = b)
    (hj : blockId (regCutBool p q wp wq) j.val = b) :
    psiVec p q wp wq i - (blockLen (regCutBool p q wp wq) n b : ℝ) * deltaVal p q ≤
      psiVec p q wp wq j := by
  have hqp : q < p := lt_trans hq_half hp_half
  have hdel0 := (deltaVal_bounds hq0 hqp hp1).1
  have habs : |psiVec p q wp wq j - psiVec p q wp wq i| ≤
      (blockLen (regCutBool p q wp wq) n b : ℝ) * deltaVal p q := by
    rcases le_total i.val j.val with hij | hji
    · have h1 := psiVec_ordered_block hq0 hq_half hp_half hp1 hirr hwp hwq hinv_p hinv_q
        hsort hij j.isLt (hi.trans hj.symm)
      have hspan : ((j.val - i.val : ℕ) : ℝ) ≤ (blockLen (regCutBool p q wp wq) n b : ℝ) := by
        exact_mod_cast block_span_le_blockLen (regCutBool p q wp wq) hij j.isLt hi hj
      exact le_trans h1 (mul_le_mul_of_nonneg_right hspan hdel0)
    · rw [abs_sub_comm]
      have h1 := psiVec_ordered_block hq0 hq_half hp_half hp1 hirr hwp hwq hinv_p hinv_q
        hsort hji i.isLt (hj.trans hi.symm)
      have hspan : ((i.val - j.val : ℕ) : ℝ) ≤ (blockLen (regCutBool p q wp wq) n b : ℝ) := by
        exact_mod_cast block_span_le_blockLen (regCutBool p q wp wq) hji i.isLt hj hi
      exact le_trans h1 (mul_le_mul_of_nonneg_right hspan hdel0)
  have hlow := (abs_le.mp habs).1
  linarith

lemma psiVec_edge {n : ℕ} {f : DetMachine n} {p q : ℝ} {wp wq : Fin n → ℝ}
    (hq0 : 0 < q) (hq_half : q < 1 / 2) (hp_half : 1 / 2 < p) (hp1 : p < 1)
    (hwp : ∀ i, 0 < wp i) (hwq : ∀ i, 0 < wq i)
    (hinv_p : stepDist f p wp = wp) (hinv_q : stepDist f q wq = wq)
    {x y : Fin n} (hedge : f x true = y ∨ f x false = y) :
    psiVec p q wp wq x - (-Real.log (minParam p q)) ≤ psiVec p q wp wq y := by
  have hqp : q < p := lt_trans hq_half hp_half
  obtain ⟨hrho0, hrho1, _, _⟩ := rhoParam_props hq0 hq_half hp_half hp1
  obtain ⟨hep, heq⟩ := edge_mass_lower_minParam hq0 hqp hp1 hinv_p hinv_q
    (fun i => le_of_lt (hwp i)) (fun i => le_of_lt (hwq i)) hedge
  have hm := minParam_pos hq0 hqp hp1
  have hlp := Real.log_le_log (mul_pos hm (hwp x)) hep
  rw [Real.log_mul (ne_of_gt hm) (ne_of_gt (hwp x))] at hlp
  have hlq := Real.log_le_log (mul_pos hm (hwq x)) heq
  rw [Real.log_mul (ne_of_gt hm) (ne_of_gt (hwq x))] at hlq
  unfold psiVec
  have h1 := mul_le_mul_of_nonneg_left hlp (le_of_lt hrho0)
  have h2 := mul_le_mul_of_nonneg_left hlq (by linarith : 0 ≤ 1 - rhoParam p q)
  linarith

lemma psiVec_global_transport {n : ℕ} {f : DetMachine n} {p q : ℝ} {wp wq : Fin n → ℝ}
    (hq0 : 0 < q) (hq_half : q < 1 / 2) (hp_half : 1 / 2 < p) (hp1 : p < 1)
    (hirr : IsIrreducible f)
    (hwp : ∀ i, 0 < wp i) (hwq : ∀ i, 0 < wq i)
    (hinv_p : stepDist f p wp = wp) (hinv_q : stepDist f q wq = wq)
    (hsort : Monotone (lamVec wp wq))
    (src dst : Fin n) :
    psiVec p q wp wq src -
      ((n - 1 : ℕ) : ℝ) * deltaVal p q -
      ((blockId (regCutBool p q wp wq) (n - 1) : ℕ) : ℝ) * (-Real.log (minParam p q)) ≤
      psiVec p q wp wq dst := by
  classical
  have hqp : q < p := lt_trans hq_half hp_half
  set reg := regCutBool p q wp wq
  set AllB := Finset.range (blockId reg (n - 1) + 1)
  set delta := deltaVal p q
  set C := -Real.log (minParam p q)
  have hdel0 := (deltaVal_bounds hq0 hqp hp1).1
  have hC0 := le_of_lt (neg_log_minParam_pos hq0 hqp hp1)
  have hmem_AllB : ∀ x : Fin n, blockId reg x.val ∈ AllB := fun x =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (blockId_mono reg (by omega : x.val ≤ n - 1)))

  suffices hgrow : ∀ rem : ℕ, ∀ S : Finset ℕ,
      S ⊆ AllB → blockId reg src.val ∈ S → AllB.card - S.card ≤ rem →
      (∀ z : Fin n, blockId reg z.val ∈ S →
        psiVec p q wp wq src - (∑ b ∈ S, (blockLen reg n b : ℝ)) * delta -
          ((S.card - 1 : ℕ) : ℝ) * C ≤ psiVec p q wp wq z) →
      ∃ T : Finset ℕ, T ⊆ AllB ∧ blockId reg src.val ∈ T ∧ blockId reg dst.val ∈ T ∧
        (∀ z : Fin n, blockId reg z.val ∈ T →
          psiVec p q wp wq src - (∑ b ∈ T, (blockLen reg n b : ℝ)) * delta -
            ((T.card - 1 : ℕ) : ℝ) * C ≤ psiVec p q wp wq z) by
    set S₀ : Finset ℕ := {blockId reg src.val}
    have hS0_sub : S₀ ⊆ AllB := Finset.singleton_subset_iff.mpr (hmem_AllB src)
    have hS0_src : blockId reg src.val ∈ S₀ := Finset.mem_singleton_self _
    have hS0_inv : ∀ z : Fin n, blockId reg z.val ∈ S₀ →
        psiVec p q wp wq src - (∑ b ∈ S₀, (blockLen reg n b : ℝ)) * delta -
          ((S₀.card - 1 : ℕ) : ℝ) * C ≤ psiVec p q wp wq z := by
      intro z hz
      have hzb : blockId reg z.val = blockId reg src.val := Finset.mem_singleton.mp hz
      simp only [S₀, Finset.card_singleton, Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero,
        Finset.sum_singleton]
      exact psiVec_same_block hq0 hq_half hp_half hp1 hirr hwp hwq hinv_p hinv_q hsort
        rfl hzb
    obtain ⟨T, hT_sub, hT_src, hT_dst, hT_inv⟩ :=
      hgrow (AllB.card - S₀.card) S₀ hS0_sub hS0_src le_rfl hS0_inv
    have hdst_bound := hT_inv dst hT_dst
    have hsum_le : (∑ b ∈ T, (blockLen reg n b : ℝ)) ≤ ((n - 1 : ℕ) : ℝ) := by
      exact_mod_cast sum_blockLen_le reg n T
    have hcard_le : T.card - 1 ≤ blockId reg (n - 1) := by
      have hc := Finset.card_le_card hT_sub
      simp only [AllB, Finset.card_range] at hc
      omega
    have hcard_cast : ((T.card - 1 : ℕ) : ℝ) ≤ ((blockId reg (n - 1) : ℕ) : ℝ) := by
      exact_mod_cast hcard_le
    have h1 := mul_le_mul_of_nonneg_right hsum_le hdel0
    have h2 := mul_le_mul_of_nonneg_right hcard_cast hC0
    dsimp only [delta, C] at hdst_bound
    linarith

  intro rem
  induction rem with
  | zero =>
    intro S hS_sub hS_src hrem hS_inv
    have hcard_ge : AllB.card ≤ S.card := by omega
    have hEq : S = AllB := Finset.eq_of_subset_of_card_le hS_sub hcard_ge
    exact ⟨S, hS_sub, hS_src, hEq ▸ hmem_AllB dst, hS_inv⟩
  | succ m ih =>
    intro S hS_sub hS_src hrem hS_inv
    by_cases hdst_in : blockId reg dst.val ∈ S
    · exact ⟨S, hS_sub, hS_src, hdst_in, hS_inv⟩
    · obtain ⟨x, y, hxS, hyS, hedge⟩ :=
        exists_pred_exit f (fun u => blockId reg u.val ∈ S) (hirr src dst) hS_src hdst_in
      set b_new := blockId reg y.val
      set S' := insert b_new S
      have hS'_sub : S' ⊆ AllB := Finset.insert_subset_iff.mpr ⟨hmem_AllB y, hS_sub⟩
      have hS'_src : blockId reg src.val ∈ S' := Finset.mem_insert_of_mem hS_src
      have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨_, hS_src⟩
      have hS'_card : S'.card = S.card + 1 := Finset.card_insert_of_notMem hyS
      have hS_lt_All : S.card < AllB.card :=
        Finset.card_lt_card ⟨hS_sub, fun hsub => hyS (hsub (hmem_AllB y))⟩
      have hrem' : AllB.card - S'.card ≤ m := by omega
      refine ih S' hS'_sub hS'_src hrem' (fun z hz => ?_)
      have hsum_S' : ∑ b ∈ S', (blockLen reg n b : ℝ) =
          (blockLen reg n b_new : ℝ) + ∑ b ∈ S, (blockLen reg n b : ℝ) :=
        Finset.sum_insert hyS
      have hcard_S' : ((S'.card - 1 : ℕ) : ℝ) = ((S.card - 1 : ℕ) : ℝ) + 1 := by
        have : S'.card - 1 = (S.card - 1) + 1 := by omega
        rw [this]; push_cast; ring
      rw [hsum_S', hcard_S']
      rcases Finset.mem_insert.mp hz with hnew | hold
      · have hx_bound := hS_inv x hxS
        have hedge_bound := psiVec_edge hq0 hq_half hp_half hp1 hwp hwq hinv_p hinv_q hedge
        have hblk_bound := psiVec_same_block hq0 hq_half hp_half hp1 hirr hwp hwq hinv_p hinv_q
          hsort (rfl : blockId reg y.val = b_new) hnew
        dsimp only [delta, C]
        linarith
      · have hz_bound := hS_inv z hold
        have hbl_nonneg : 0 ≤ (blockLen reg n b_new : ℝ) * delta :=
          mul_nonneg (Nat.cast_nonneg _) hdel0
        linarith

/-! ### Section V: One-Sided First-Crossing Transport (`1/2 ≤ q < p < 1`) -/

def blockMembers (reg' : ℕ → Bool) (n b : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun i => blockId reg' i = b)

def leftEnd (reg' : ℕ → Bool) (n b : ℕ) : ℕ :=
  if h : (blockMembers reg' n b).Nonempty then (blockMembers reg' n b).min' h else 0

lemma leftEnd_props (reg' : ℕ → Bool) {n b : ℕ} (z : Fin n)
    (hz : blockId reg' z.val = b) :
    leftEnd reg' n b < n ∧
      blockId reg' (leftEnd reg' n b) = b ∧
      leftEnd reg' n b ≤ z.val ∧
      (reg' (leftEnd reg' n b) = false → z.val = leftEnd reg' n b) := by
  have hz_mem : z.val ∈ blockMembers reg' n b :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr z.isLt, hz⟩
  have hne : (blockMembers reg' n b).Nonempty := ⟨z.val, hz_mem⟩
  have hle_eq : leftEnd reg' n b = (blockMembers reg' n b).min' hne := by
    unfold leftEnd; simp [hne]
  have hmin_mem : leftEnd reg' n b ∈ blockMembers reg' n b := by
    rw [hle_eq]; exact Finset.min'_mem _ hne
  obtain ⟨hmin_range, hmin_bid⟩ := Finset.mem_filter.mp hmin_mem
  have hmin_le : leftEnd reg' n b ≤ z.val := by
    rw [hle_eq]; exact Finset.min'_le _ z.val hz_mem
  refine ⟨Finset.mem_range.mp hmin_range, hmin_bid, hmin_le, fun hfalse => ?_⟩
  by_contra hneq
  have hlt : leftEnd reg' n b < z.val := by omega
  have hall := (blockId_eq_iff_all_reg reg' hmin_le).mp (hmin_bid.trans hz.symm)
  have htrue := hall (leftEnd reg' n b) (Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩)
  rw [hfalse] at htrue
  exact Bool.noConfusion htrue

lemma log_wq_ordered_right {n : ℕ} {f : DetMachine n} {p q : ℝ} {wp wq : Fin n → ℝ}
    (hq_half : 1 / 2 ≤ q) (hqp : q < p) (hp1 : p < 1)
    (hirr : IsIrreducible f)
    (hwp : ∀ i, 0 < wp i) (hwq : ∀ i, 0 < wq i)
    (hinv_p : stepDist f p wp = wp) (hinv_q : stepDist f q wq = wq)
    (hsort : Monotone (lamVec wp wq))
    (r_val : ℕ)
    {u z : ℕ} (huz : u ≤ z) (hzn : z < n)
    (hblk : blockId (fun k => decide (r_val < k) && regCutBool p q wp wq k) u =
            blockId (fun k => decide (r_val < k) && regCutBool p q wp wq k) z) :
    Real.log (wq ⟨u, Nat.lt_of_le_of_lt huz hzn⟩) - ((z - u : ℕ) : ℝ) * deltaVal p q ≤
      Real.log (wq ⟨z, hzn⟩) := by
  have hq0 : 0 < q := by linarith
  have h1q : 0 < 1 - q := by linarith
  have hlog_q_nonneg : 0 ≤ Real.log (q / (1 - q)) :=
    Real.log_nonneg ((one_le_div h1q).mpr (by linarith))
  set reg' := fun k => decide (r_val < k) && regCutBool p q wp wq k
  induction z with
  | zero =>
    have hu0 : u = 0 := by omega
    subst hu0; simp
  | succ m ih =>
    by_cases hum : u ≤ m
    · have hm_lt : m < n := Nat.lt_of_succ_lt hzn
      have hall := (blockId_eq_iff_all_reg reg' huz).mp hblk
      have hall_m : ∀ k ∈ Finset.Ico u m, reg' k = true := fun k hk =>
        hall k (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hk).1,
          Nat.lt_succ_of_lt (Finset.mem_Ico.mp hk).2⟩)
      have hprev := ih hum hm_lt ((blockId_eq_iff_all_reg reg' hum).mpr hall_m)
      have hm_reg' : reg' m = true := hall m (Finset.mem_Ico.mpr ⟨hum, Nat.lt_succ_self m⟩)
      have hm_reg : isRegularCut p q wp wq m := by
        simp only [reg', Bool.and_eq_true] at hm_reg'
        exact (regCutBool_eq_true_iff p q wp wq m).mp hm_reg'.2
      have hdrift := (regular_cut_log_drift hq0 hqp hp1 hirr hwp hwq hinv_p hinv_q
        hsort hm_reg).1
      have hlow := (abs_le.mp hdrift).1
      have hlog_div : Real.log (wq ⟨m + 1, hzn⟩ / wq ⟨m, hm_lt⟩) =
          Real.log (wq ⟨m + 1, hzn⟩) - Real.log (wq ⟨m, hm_lt⟩) :=
        Real.log_div (ne_of_gt (hwq _)) (ne_of_gt (hwq _))
      rw [hlog_div] at hlow
      have hnat : ((m + 1 - u : ℕ) : ℝ) = ((m - u : ℕ) : ℝ) + 1 := by
        have : m + 1 - u = (m - u) + 1 := by omega
        rw [this]; push_cast; ring
      rw [hnat]
      linarith
    · have heq : u = m + 1 := by omega
      subst heq; simp

lemma oneSided_first_crossing_transport {n : ℕ} {f : DetMachine n} {p q : ℝ}
    {wp wq : Fin n → ℝ}
    (hq_half : 1 / 2 ≤ q) (hqp : q < p) (hp1 : p < 1)
    (hirr : IsIrreducible f)
    (hwp : ∀ i, 0 < wp i) (hwq : ∀ i, 0 < wq i)
    (hinv_p : stepDist f p wp = wp) (hinv_q : stepDist f q wq = wq)
    (hsort : Monotone (lamVec wp wq))
    (r dst : Fin n) :
    Real.log (wq r) -
      ((n - 1 : ℕ) : ℝ) * deltaVal p q -
      ((blockId (regCutBool p q wp wq) (n - 1) + r.val : ℕ) : ℝ) * (-Real.log (minParam p q)) ≤
      Real.log (wq dst) := by
  classical
  have hq0 : 0 < q := by linarith
  set reg := regCutBool p q wp wq
  set reg' := fun k => decide (r.val < k) && reg k
  set AllB' := Finset.range (blockId reg' (n - 1) + 1)
  set delta := deltaVal p q
  set C := -Real.log (minParam p q)
  have hdel0 := (deltaVal_bounds hq0 hqp hp1).1
  have hC0 := le_of_lt (neg_log_minParam_pos hq0 hqp hp1)
  have hm_pos := minParam_pos hq0 hqp hp1
  have hmem_AllB' : ∀ x : Fin n, blockId reg' x.val ∈ AllB' := fun x =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (blockId_mono reg' (by omega : x.val ≤ n - 1)))

  have hB'_le : blockId reg' (n - 1) ≤ blockId reg (n - 1) + r.val := by
    set NR' := (Finset.range (n - 1)).filter (fun k => reg' k = false)
    set NR := (Finset.range (n - 1)).filter (fun k => reg k = false)
    have heq' : blockId reg' (n - 1) = NR'.card := by
      unfold blockId
      have : ∀ k, (if reg' k then 0 else 1) = if reg' k = false then 1 else 0 := by
        intro k; cases reg' k <;> rfl
      simp_rw [this]; rw [Finset.sum_boole]; simp [NR']
    have heq0 : blockId reg (n - 1) = NR.card := by
      unfold blockId
      have : ∀ k, (if reg k then 0 else 1) = if reg k = false then 1 else 0 := by
        intro k; cases reg k <;> rfl
      simp_rw [this]; rw [Finset.sum_boole]; simp [NR]
    have hsub : NR' ⊆ NR ∪ Finset.Icc 1 r.val := by
      intro k hk
      obtain ⟨hk_range, hk_f⟩ := Finset.mem_filter.mp hk
      by_cases hkr : reg k = false
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk_range, hkr⟩)
      · have hkr_true : reg k = true := by cases h : reg k <;> simp_all
        have hreg_k : isRegularCut p q wp wq k := (regCutBool_eq_true_iff p q wp wq k).mp hkr_true
        have hk_ge1 : 1 ≤ k := hreg_k.1
        have hnot_gt : ¬ r.val < k := by
          intro hgt
          have ht : reg' k = true := by simp [reg', hgt, hkr_true]
          rw [ht] at hk_f; exact Bool.noConfusion hk_f
        exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨hk_ge1, by omega⟩)
    rw [heq', heq0]
    calc NR'.card ≤ (NR ∪ Finset.Icc 1 r.val).card := Finset.card_le_card hsub
      _ ≤ NR.card + (Finset.Icc 1 r.val).card := Finset.card_union_le _ _
      _ ≤ NR.card + r.val := by simp

  have hwalk : ∀ curr : Fin n, Reach f r curr →
      ∃ M : Finset ℕ,
        M ⊆ AllB' ∧
        blockId reg' r.val ∈ M ∧
        blockId reg' curr.val ∈ M ∧
        (∀ b ∈ AllB', reg' (leftEnd reg' n b) = true → leftEnd reg' n b ≤ curr.val → b ∈ M) ∧
        (∀ z : Fin n, blockId reg' z.val ∈ M →
          Real.log (wq r) - (∑ b ∈ M, (blockLen reg' n b : ℝ)) * delta -
            ((M.card - 1 : ℕ) : ℝ) * C ≤ Real.log (wq z)) := by
    intro curr hreach
    induction hreach with
    | refl =>
      refine ⟨{blockId reg' r.val}, Finset.singleton_subset_iff.mpr (hmem_AllB' r),
        Finset.mem_singleton_self _, Finset.mem_singleton_self _, ?_, ?_⟩
      · intro b _ hreg_u hle
        have hgt : r.val < leftEnd reg' n b := by
          dsimp [reg'] at hreg_u
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hreg_u
          exact hreg_u.1
        omega
      · intro z hz
        have hzb : blockId reg' z.val = blockId reg' r.val := Finset.mem_singleton.mp hz
        obtain ⟨_, _, _, hsing⟩ := leftEnd_props reg' r rfl
        have hr_reg_false : reg' (leftEnd reg' n (blockId reg' r.val)) = false := by
          obtain ⟨_, _, hle_r, _⟩ := leftEnd_props reg' r rfl
          have hnot : ¬ r.val < leftEnd reg' n (blockId reg' r.val) := by omega
          simp [reg', hnot]
        have hr_eq : r.val = leftEnd reg' n (blockId reg' r.val) := hsing hr_reg_false
        obtain ⟨_, _, _, hz_sing⟩ := leftEnd_props reg' z hzb
        have hz_eq : z.val = leftEnd reg' n (blockId reg' r.val) := hz_sing hr_reg_false
        have hzr : z = r := Fin.ext (hz_eq.trans hr_eq.symm)
        subst hzr
        simp only [Finset.card_singleton, Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero,
          Finset.sum_singleton]
        have hbl0 : 0 ≤ (blockLen reg' n (blockId reg' z.val) : ℝ) * delta :=
          mul_nonneg (Nat.cast_nonneg _) hdel0
        linarith
    | @tail x y _ hstep ih =>
      obtain ⟨M, hM_sub, hM_r, hM_x, hM_cross, hM_mass⟩ := ih
      set Cross : Finset ℕ :=
        (AllB' \ M).filter (fun b =>
          reg' (leftEnd reg' n b) &&
          decide (x.val < leftEnd reg' n b ∧ leftEnd reg' n b ≤ y.val))
      set Dest : Finset ℕ :=
        if blockId reg' y.val ∈ M ∪ Cross then ∅ else {blockId reg' y.val}
      set M' : Finset ℕ := (M ∪ Cross) ∪ Dest
      have hCross_sub : Cross ⊆ AllB' :=
        le_trans (Finset.filter_subset _ _) Finset.sdiff_subset
      have hDest_sub : Dest ⊆ AllB' := by
        dsimp [Dest]
        split_ifs
        · exact Finset.empty_subset _
        · exact Finset.singleton_subset_iff.mpr (hmem_AllB' y)
      have hM'_sub : M' ⊆ AllB' :=
        Finset.union_subset (Finset.union_subset hM_sub hCross_sub) hDest_sub
      have hM_sub_M' : M ⊆ M' :=
        le_trans Finset.subset_union_left Finset.subset_union_left
      have hM'_r : blockId reg' r.val ∈ M' := hM_sub_M' hM_r
      have hM'_y : blockId reg' y.val ∈ M' := by
        dsimp [M', Dest]
        by_cases h : blockId reg' y.val ∈ M ∪ Cross <;> simp [h]
      have hM'_cross : ∀ b ∈ AllB', reg' (leftEnd reg' n b) = true →
          leftEnd reg' n b ≤ y.val → b ∈ M' := by
        intro b hb_all hreg_u hle_y
        by_cases hbM : b ∈ M
        · exact hM_sub_M' hbM
        · have hnot_le_x : ¬ leftEnd reg' n b ≤ x.val :=
            fun hle_x => hbM (hM_cross b hb_all hreg_u hle_x)
          have hgt_x : x.val < leftEnd reg' n b := by omega
          have hbC : b ∈ Cross := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hb_all, hbM⟩, ?_⟩
            simp [hreg_u, hgt_x, hle_y]
          exact Finset.subset_union_left (Finset.mem_union_right _ hbC)
      refine ⟨M', hM'_sub, hM'_r, hM'_y, hM'_cross, ?_⟩
      intro z hz
      have hdisj_MC : Disjoint M Cross :=
        Disjoint.mono_right (Finset.filter_subset _ _) disjoint_sdiff_self_right
      have hdisj_MCD : Disjoint (M ∪ Cross) Dest := by
        dsimp [Dest]
        split_ifs with h
        · exact Finset.disjoint_empty_right _
        · exact Finset.disjoint_singleton_right.mpr h
      have hM_pos : 1 ≤ M.card := Finset.card_pos.mpr ⟨_, hM_r⟩
      have hM'_card : M'.card = M.card + Cross.card + Dest.card := by
        dsimp [M']
        rw [Finset.card_union_of_disjoint hdisj_MCD, Finset.card_union_of_disjoint hdisj_MC]
      have hsum_M' : ∑ b ∈ M', (blockLen reg' n b : ℝ) =
          (∑ b ∈ M, (blockLen reg' n b : ℝ)) +
          (∑ b ∈ Cross, (blockLen reg' n b : ℝ)) +
          (∑ b ∈ Dest, (blockLen reg' n b : ℝ)) := by
        dsimp [M']
        rw [Finset.sum_union hdisj_MCD, Finset.sum_union hdisj_MC]
      have hsum_CD_nonneg :
          0 ≤ (∑ b ∈ Cross, (blockLen reg' n b : ℝ)) +
              (∑ b ∈ Dest, (blockLen reg' n b : ℝ)) :=
        add_nonneg (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))
          (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))

      rcases Finset.mem_union.mp hz with hMC | hD
      · rcases Finset.mem_union.mp hMC with h_in_M | h_in_C
        · have hcard_ge : ((M.card - 1 : ℕ) : ℝ) ≤ ((M'.card - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : M.card - 1 ≤ M'.card - 1)
          have h1 := hM_mass z h_in_M
          have h2 := mul_le_mul_of_nonneg_right hcard_ge hC0
          have h3 := mul_nonneg hsum_CD_nonneg hdel0
          dsimp only [delta, C] at h1 ⊢
          rw [hsum_M']
          linarith
        · have hC_pos : 1 ≤ Cross.card := Finset.card_pos.mpr ⟨_, h_in_C⟩
          have hcard_ge : ((M.card - 1 : ℕ) : ℝ) + 1 ≤ ((M'.card - 1 : ℕ) : ℝ) := by
            have : (M.card - 1) + 1 ≤ M'.card - 1 := by omega
            exact_mod_cast this
          obtain ⟨_, hfilt⟩ := Finset.mem_filter.mp h_in_C
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hfilt
          rcases hfilt with ⟨hreg_u', hxu, huy⟩
          set b := blockId reg' z.val
          obtain ⟨hu_lt, hu_bid, hu_le_z, _⟩ := leftEnd_props reg' z (rfl : blockId reg' z.val = b)
          have hreg_u : isRegularCut p q wp wq (leftEnd reg' n b) := by
            dsimp [reg'] at hreg_u'
            simp only [Bool.and_eq_true] at hreg_u'
            exact (regCutBool_eq_true_iff p q wp wq _).mp hreg_u'.2
          have hbypass := block_no_bypass hq0 hqp hp1 hirr hwp hwq hinv_p hinv_q hsort
            hreg_u hxu huy hstep
          dsimp only at hbypass
          have hlog_byp := Real.log_le_log (mul_pos hm_pos (hwq x)) hbypass
          rw [Real.log_mul (ne_of_gt hm_pos) (ne_of_gt (hwq x))] at hlog_byp
          have hright := log_wq_ordered_right hq_half hqp hp1 hirr hwp hwq hinv_p hinv_q
            hsort r.val hu_le_z z.isLt (hu_bid.trans rfl)
          have hz_eta : (⟨z.val, z.isLt⟩ : Fin n) = z := Fin.eta z z.isLt
          have hu_eq : (⟨leftEnd reg' n (blockId reg' z.val),
              Nat.lt_of_le_of_lt hu_le_z z.isLt⟩ : Fin n) = ⟨leftEnd reg' n b, hu_lt⟩ := rfl
          rw [hz_eta, hu_eq] at hright
          change Real.log (wq ⟨leftEnd reg' n b, hu_lt⟩) -
            ((z.val - leftEnd reg' n b : ℕ) : ℝ) * delta ≤ Real.log (wq z) at hright
          have hspan : ((z.val - leftEnd reg' n b : ℕ) : ℝ) ≤ (blockLen reg' n b : ℝ) := by
            exact_mod_cast block_span_le_blockLen reg' hu_le_z z.isLt hu_bid rfl
          have hbl_in_C : (blockLen reg' n b : ℝ) ≤ ∑ b' ∈ Cross, (blockLen reg' n b' : ℝ) :=
            Finset.single_le_sum (fun _ _ => Nat.cast_nonneg _) h_in_C
          have hD0 : 0 ≤ ∑ b' ∈ Dest, (blockLen reg' n b' : ℝ) :=
            Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
          have hx_bound := hM_mass x hM_x
          have hspan_CD : ((z.val - leftEnd reg' n b : ℕ) : ℝ) ≤
              (∑ b' ∈ Cross, (blockLen reg' n b' : ℝ)) +
              (∑ b' ∈ Dest, (blockLen reg' n b' : ℝ)) := by linarith
          have hdel_step := mul_le_mul_of_nonneg_right hspan_CD hdel0
          have hC_step := mul_le_mul_of_nonneg_right hcard_ge hC0
          dsimp only [delta, C] at hx_bound hright hdel_step hC_step ⊢
          rw [hsum_M']
          linarith
      · dsimp [Dest] at hD
        by_cases hcond : blockId reg' y.val ∈ M ∪ Cross
        · simp only [hcond, ↓reduceIte] at hD; exact absurd hD (Finset.notMem_empty _)
        · simp only [hcond, ↓reduceIte] at hD
          have hzb : blockId reg' z.val = blockId reg' y.val := Finset.mem_singleton.mp hD
          obtain ⟨_, _, hy_ge_u, hy_sing⟩ := leftEnd_props reg' y rfl
          have hreg_y_false : reg' (leftEnd reg' n (blockId reg' y.val)) = false := by
            cases hr_b : reg' (leftEnd reg' n (blockId reg' y.val)) with
            | false => rfl
            | true =>
              exfalso
              by_cases hbM : blockId reg' y.val ∈ M
              · exact hcond (Finset.mem_union_left _ hbM)
              · have hnot_le_x : ¬ leftEnd reg' n (blockId reg' y.val) ≤ x.val :=
                  fun hle_x => hbM (hM_cross _ (hmem_AllB' y) hr_b hle_x)
                have hbC : blockId reg' y.val ∈ Cross := by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hmem_AllB' y, hbM⟩, ?_⟩
                  simp [hr_b, show x.val < leftEnd reg' n (blockId reg' y.val) by omega, hy_ge_u]
                exact hcond (Finset.mem_union_right _ hbC)
          obtain ⟨_, _, _, hz_sing⟩ := leftEnd_props reg' z hzb
          have hzy : z = y := Fin.ext ((hz_sing hreg_y_false).trans (hy_sing hreg_y_false).symm)
          subst hzy
          have hDest_card : Dest.card = 1 := by
            dsimp [Dest]; simp [hcond]
          have hcard_ge : ((M.card - 1 : ℕ) : ℝ) + 1 ≤ ((M'.card - 1 : ℕ) : ℝ) := by
            have : (M.card - 1) + 1 ≤ M'.card - 1 := by omega
            exact_mod_cast this
          have hedge_q := (edge_mass_lower_minParam hq0 hqp hp1 hinv_p hinv_q
            (fun i => le_of_lt (hwp i)) (fun i => le_of_lt (hwq i)) hstep).2
          have hlog_edge := Real.log_le_log (mul_pos hm_pos (hwq x)) hedge_q
          rw [Real.log_mul (ne_of_gt hm_pos) (ne_of_gt (hwq x))] at hlog_edge
          have hx_bound := hM_mass x hM_x
          have hC_step := mul_le_mul_of_nonneg_right hcard_ge hC0
          have hdel_step := mul_nonneg hsum_CD_nonneg hdel0
          dsimp only [delta, C] at hx_bound hC_step hdel_step ⊢
          rw [hsum_M']
          linarith

  obtain ⟨M, hM_sub, _, hM_dst, _, hM_mass⟩ := hwalk dst (hirr r dst)
  have hdst_bound := hM_mass dst hM_dst
  have hsum_le : (∑ b ∈ M, (blockLen reg' n b : ℝ)) ≤ ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast sum_blockLen_le reg' n M
  have hcard_le : M.card - 1 ≤ blockId reg (n - 1) + r.val := by
    have hc := Finset.card_le_card hM_sub
    simp only [AllB', Finset.card_range] at hc
    omega
  have hcard_cast : ((M.card - 1 : ℕ) : ℝ) ≤
      ((blockId reg (n - 1) + r.val : ℕ) : ℝ) := by
    exact_mod_cast hcard_le
  have h1 := mul_le_mul_of_nonneg_right hsum_le hdel0
  have h2 := mul_le_mul_of_nonneg_right hcard_cast hC0
  dsimp only [delta, C] at hdst_bound
  linarith

/-! ### Section VIII: Deficit Algebra and Unified Core Bound (`1/2 < p`) -/

lemma deficit_cutLoss_and_rank_bound {n N : ℕ} {f : DetMachine n} {p q : ℝ}
    {wp wq : Fin n → ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hnN : n ≤ N)
    (hirr : IsIrreducible f)
    (hwp : ∀ i, 0 < wp i) (hwq : ∀ i, 0 < wq i)
    (hinv_p : stepDist f p wp = wp) (hinv_q : stepDist f q wq = wq)
    (hsort : Monotone (lamVec wp wq))
    {r t : Fin n} {W : ℝ}
    (hr_lam : Real.log (lamVec wp wq r) ≤ -W)
    (ht_lam : W ≤ Real.log (lamVec wp wq t))
    (hW_pos : 0 < W) :
    let g := 2 * E_rand p q
    let Delta_star := ((N - 1 : ℕ) : ℝ) * g - 2 * W
    r.val < t.val ∧
      ∑ k ∈ Finset.range (n - 1), cutLoss p q wp wq k ≤ Delta_star ∧
      (r.val : ℝ) * g ≤ Delta_star ∧
      0 ≤ Delta_star := by
  dsimp only
  set g := 2 * E_rand p q
  have he_pos := E_rand_pos hq0 hqp hp1
  have hg_pos : 0 < g := by linarith
  have hlt_pos : 0 < lamVec wp wq t := div_pos (hwp t) (hwq t)
  have hlr_pos : 0 < lamVec wp wq r := div_pos (hwp r) (hwq r)
  have hrt : r.val < t.val := by
    by_contra hnot
    have htr : t ≤ r := Fin.le_def.mpr (by omega)
    have hmono := hsort htr
    have hlog_mono := Real.log_le_log hlt_pos hmono
    linarith
  have htel := cut_loss_telescope p q hwp hwq (le_of_lt hrt) t.isLt
  have hlog_div : Real.log (lamVec wp wq t / lamVec wp wq r) =
      Real.log (lamVec wp wq t) - Real.log (lamVec wp wq r) :=
    Real.log_div (ne_of_gt hlt_pos) (ne_of_gt hlr_pos)
  have h2W_le : 2 * W ≤ ((t.val : ℝ) - (r.val : ℝ)) * g -
      ∑ k ∈ Finset.Ico r.val t.val, cutLoss p q wp wq k := by
    have ht_eq : (⟨t.val, t.isLt⟩ : Fin n) = t := Fin.eta t t.isLt
    have hr_eq : (⟨r.val, Nat.lt_of_le_of_lt (le_of_lt hrt) t.isLt⟩ : Fin n) = r :=
      Fin.eta r _
    rw [ht_eq, hr_eq, hlog_div] at htel
    change _ = ((t.val : ℝ) - (r.val : ℝ)) * g - _ at htel
    linarith
  have ht_le_nm1 : t.val ≤ n - 1 := by omega
  have hr_le_t : r.val ≤ t.val := le_of_lt hrt
  have hsum_split : ∑ k ∈ Finset.range (n - 1), cutLoss p q wp wq k =
      (∑ k ∈ Finset.Ico 0 r.val, cutLoss p q wp wq k) +
      (∑ k ∈ Finset.Ico r.val t.val, cutLoss p q wp wq k) +
      (∑ k ∈ Finset.Ico t.val (n - 1), cutLoss p q wp wq k) := by
    rw [← Nat.Ico_zero_eq_range,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le t.val) ht_le_nm1,
      ← Finset.sum_Ico_consecutive _ (Nat.zero_le r.val) hr_le_t]
  have hleft_le : ∑ k ∈ Finset.Ico 0 r.val, cutLoss p q wp wq k ≤ (r.val : ℝ) * g := by
    calc ∑ k ∈ Finset.Ico 0 r.val, cutLoss p q wp wq k
        ≤ ∑ _k ∈ Finset.Ico 0 r.val, g :=
          Finset.sum_le_sum (fun k _ =>
            (cutLoss_bounds hq0 hqp hp1 hirr hwp hwq hinv_p hinv_q hsort k).2)
      _ = (r.val : ℝ) * g := by simp [Finset.sum_const, nsmul_eq_mul]
  have hright_le : ∑ k ∈ Finset.Ico t.val (n - 1), cutLoss p q wp wq k ≤
      (((n - 1 : ℕ) : ℝ) - (t.val : ℝ)) * g := by
    calc ∑ k ∈ Finset.Ico t.val (n - 1), cutLoss p q wp wq k
        ≤ ∑ _k ∈ Finset.Ico t.val (n - 1), g :=
          Finset.sum_le_sum (fun k _ =>
            (cutLoss_bounds hq0 hqp hp1 hirr hwp hwq hinv_p hinv_q hsort k).2)
      _ = (((n - 1) - t.val : ℕ) : ℝ) * g := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = (((n - 1 : ℕ) : ℝ) - (t.val : ℝ)) * g := by rw [Nat.cast_sub ht_le_nm1]
  have hn_le_N_sub : ((n - 1 : ℕ) : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n - 1 ≤ N - 1)
  have hmid_nonneg : 0 ≤ ∑ k ∈ Finset.Ico r.val t.val, cutLoss p q wp wq k :=
    Finset.sum_nonneg (fun k _ =>
      (cutLoss_bounds hq0 hqp hp1 hirr hwp hwq hinv_p hinv_q hsort k).1)
  have hall_nonneg : 0 ≤ ∑ k ∈ Finset.range (n - 1), cutLoss p q wp wq k :=
    Finset.sum_nonneg (fun k _ =>
      (cutLoss_bounds hq0 hqp hp1 hirr hwp hwq hinv_p hinv_q hsort k).1)
  have hn_mul : ((n - 1 : ℕ) : ℝ) * g ≤ ((N - 1 : ℕ) : ℝ) * g :=
    mul_le_mul_of_nonneg_right hn_le_N_sub (le_of_lt hg_pos)
  have hD_le : ∑ k ∈ Finset.range (n - 1), cutLoss p q wp wq k ≤
      ((N - 1 : ℕ) : ℝ) * g - 2 * W := by
    rw [hsum_split]
    linarith
  have ht_le_Nm1 : (t.val : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : t.val ≤ N - 1)
  have hrg_le : (r.val : ℝ) * g ≤ ((N - 1 : ℕ) : ℝ) * g - 2 * W := by
    have h1 : ((t.val : ℝ) - (r.val : ℝ)) * g ≤ (((N - 1 : ℕ) : ℝ) - (r.val : ℝ)) * g :=
      mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hg_pos)
    linarith
  exact ⟨hrt, hD_le, hrg_le, le_trans hall_nonneg hD_le⟩

lemma solve_deficit_to_error_bound {N : ℕ} {p q P : ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hN : 1 ≤ N) (hP_pos : 0 < P)
    (hW_bound :
      let g := 2 * E_rand p q
      let C := -Real.log (minParam p q)
      let A := 3 / tau p q + 1 / g
      let W := Real.log (1 / (2 * (N : ℝ) * P))
      let Delta_star := ((N - 1 : ℕ) : ℝ) * g - 2 * W
      W ≤ (3 / 8 : ℝ) * g * (N : ℝ) + g + 8 * C + 2 * C * A * Delta_star) :
    (c0_const p q / (N : ℝ)) * Real.exp (-(E_rand p q - eta p q) * (N : ℝ)) ≤ P := by
  set g := 2 * E_rand p q
  set C := -Real.log (minParam p q)
  set A := 3 / tau p q + 1 / g
  set W := Real.log (1 / (2 * (N : ℝ) * P))
  set Delta_star := ((N - 1 : ℕ) : ℝ) * g - 2 * W
  change W ≤ (3 / 8 : ℝ) * g * (N : ℝ) + g + 8 * C + 2 * C * A * Delta_star at hW_bound
  have he_pos := E_rand_pos hq0 hqp hp1
  have hg_pos : 0 < g := by linarith
  have hC_pos := neg_log_minParam_pos hq0 hqp hp1
  have htau_pos := tau_pos hq0 hqp hp1
  have hA_pos : 0 < A := by positivity
  have hden_pos : 0 < 1 + 4 * C * A := by positivity
  have hNm1_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub hN, Nat.cast_one]
  have h2W_eq : 2 * W = ((N : ℝ) - 1) * g - Delta_star := by
    simp only [Delta_star, hNm1_cast]; ring
  have hlin_delta : (1 + 4 * C * A) * Delta_star ≥ (g / 4) * (N : ℝ) - 3 * g - 16 * C := by
    linarith
  have hdelta_ge : Delta_star ≥ ((g / 4) * (N : ℝ) - 3 * g - 16 * C) / (1 + 4 * C * A) := by
    rw [ge_iff_le, div_le_iff₀ hden_pos]
    linarith
  have hW_le_final : W ≤ (E_rand p q - eta p q) * (N : ℝ) + K_const p q := by
    have hW_half : W ≤ ((N : ℝ) * g - Delta_star) / 2 := by linarith
    have htarget : ((N : ℝ) * g -
        ((g / 4) * (N : ℝ) - 3 * g - 16 * C) / (1 + 4 * C * A)) / 2 =
        (E_rand p q - eta p q) * (N : ℝ) + K_const p q := by
      have hd' : 0 < 1 + 4 * (-Real.log (minParam p q)) *
          (3 / tau p q + 1 / (2 * E_rand p q)) := hden_pos
      dsimp only [g, C, A]
      unfold eta K_const
      field_simp [ne_of_gt hd']
      ring
    linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have h2NP_pos : 0 < 2 * (N : ℝ) * P := by positivity
  have hexp := Real.exp_le_exp.mpr hW_le_final
  rw [Real.exp_log (div_pos one_pos h2NP_pos)] at hexp
  have hinv_le : (1 / (2 * (N : ℝ) * P)) * P ≤
      Real.exp ((E_rand p q - eta p q) * (N : ℝ) + K_const p q) * P :=
    mul_le_mul_of_nonneg_right hexp (le_of_lt hP_pos)
  have hlhs : (1 / (2 * (N : ℝ) * P)) * P = 1 / (2 * (N : ℝ)) := by
    field_simp [ne_of_gt hN_pos, ne_of_gt hP_pos]
  rw [hlhs] at hinv_le
  set E_pos := Real.exp ((E_rand p q - eta p q) * (N : ℝ) + K_const p q)
  have hE_pos : 0 < E_pos := Real.exp_pos _
  have hP_ge : (1 / (2 * (N : ℝ))) / E_pos ≤ P :=
    (div_le_iff₀ hE_pos).mpr (by linarith [hinv_le])
  refine le_trans ?_ hP_ge
  unfold c0_const
  have hexp_neg : Real.exp (-K_const p q) * Real.exp (-(E_rand p q - eta p q) * (N : ℝ)) =
      1 / E_pos := by
    rw [← Real.exp_add]
    have : -K_const p q + -(E_rand p q - eta p q) * (N : ℝ) =
        -((E_rand p q - eta p q) * (N : ℝ) + K_const p q) := by ring
    rw [this, Real.exp_neg, one_div]
  have hrew : (Real.exp (-K_const p q) / 2 / (N : ℝ)) *
      Real.exp (-(E_rand p q - eta p q) * (N : ℝ)) =
      (1 / (2 * (N : ℝ))) *
      (Real.exp (-K_const p q) * Real.exp (-(E_rand p q - eta p q) * (N : ℝ))) := by ring
  rw [hrew, hexp_neg]
  ring_nf
  exact le_rfl

lemma trivial_large_error_bound {N : ℕ} {p q P : ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hN : 1 ≤ N) (hP : 1 / (2 * (N : ℝ)) ≤ P) :
    (c0_const p q / (N : ℝ)) * Real.exp (-(E_rand p q - eta p q) * (N : ℝ)) ≤ P := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hc0_lt := c0_const_lt_half hq0 hqp hp1
  have heta := eta_pos_and_lt_E_rand hq0 hqp hp1
  have hexp_le1 : Real.exp (-(E_rand p q - eta p q) * (N : ℝ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 < (E_rand p q - eta p q) * (N : ℝ) := mul_pos (by linarith) hN_pos
    linarith
  have hc0_div : c0_const p q / (N : ℝ) ≤ 1 / (2 * (N : ℝ)) := by
    rw [div_le_div_iff₀ hN_pos (by positivity)]
    nlinarith
  calc (c0_const p q / (N : ℝ)) * Real.exp (-(E_rand p q - eta p q) * (N : ℝ))
      ≤ (1 / (2 * (N : ℝ))) * 1 :=
        mul_le_mul hc0_div hexp_le1 (le_of_lt (Real.exp_pos _)) (by positivity)
    _ = 1 / (2 * (N : ℝ)) := mul_one _
    _ ≤ P := hP

/-! ### Core Bound 1: Two-Absorber Reset System (`1/2 < p`, then all `0 < q < p < 1`) -/

lemma absorbing_core_gt_half {n N : ℕ} {f : DetMachine n} {p q P : ℝ}
    {wp wq : Fin n → ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) (hp_half : 1 / 2 < p)
    (hN : 1 ≤ N) (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (hirr : IsIrreducible f)
    (hwp : ∀ i, 0 < wp i) (hwq : ∀ i, 0 < wq i)
    (hinv_p : stepDist f p wp = wp) (hinv_q : stepDist f q wq = wq)
    {i_q i_p i_h : Fin n}
    (hiq_q : 1 / (N : ℝ) ≤ wq i_q) (hiq_q1 : wq i_q ≤ 1) (hiq_p : wp i_q ≤ 2 * P)
    (hip_p : 1 / (N : ℝ) ≤ wp i_p) (hip_p1 : wp i_p ≤ 1) (hip_q : wq i_p ≤ 2 * P)
    (hih_p : 1 ≤ wp i_h) (hih_q : 1 ≤ wq i_h) :
    (c0_const p q / (N : ℝ)) * Real.exp (-(E_rand p q - eta p q) * (N : ℝ)) ≤ P := by
  by_cases hP_large : 1 / (2 * (N : ℝ)) ≤ P
  · exact trivial_large_error_bound hq0 hqp hp1 hN hP_large
  · have hP_lt : P < 1 / (2 * (N : ℝ)) := lt_of_not_ge hP_large
    have hP_pos : 0 < P := by linarith [hwp i_q]
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    set σ := sortPerm wp wq
    set f' := permMachine σ f
    set wp' := permVec σ wp
    set wq' := permVec σ wq
    have hirr' : IsIrreducible f' := isIrreducible_perm σ hirr
    have hwp' : ∀ i, 0 < wp' i := fun i => hwp (σ i)
    have hwq' : ∀ i, 0 < wq' i := fun i => hwq (σ i)
    have hinv_p' : stepDist f' p wp' = wp' := by
      rw [stepDist_perm]; dsimp [wp', permVec]; simp [hinv_p]
    have hinv_q' : stepDist f' q wq' = wq' := by
      rw [stepDist_perm]; dsimp [wq', permVec]; simp [hinv_q]
    have hsort' : Monotone (lamVec wp' wq') := monotone_lamVec_perm wp wq
    set r : Fin n := σ.symm i_q
    set t : Fin n := σ.symm i_p
    set h : Fin n := σ.symm i_h
    have hr_wq : wq' r = wq i_q := by simp [wq', permVec, r]
    have hr_wp : wp' r = wp i_q := by simp [wp', permVec, r]
    have ht_wp : wp' t = wp i_p := by simp [wp', permVec, t]
    have ht_wq : wq' t = wq i_p := by simp [wq', permVec, t]
    have hh_wp : wp' h = wp i_h := by simp [wp', permVec, h]
    have hh_wq : wq' h = wq i_h := by simp [wq', permVec, h]

    set g := 2 * E_rand p q
    set C := -Real.log (minParam p q)
    set A := 3 / tau p q + 1 / g
    set W := Real.log (1 / (2 * (N : ℝ) * P))
    set Delta_star := ((N - 1 : ℕ) : ℝ) * g - 2 * W
    have h2NP_lt1 : 2 * (N : ℝ) * P < 1 := by
      have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ))).mp hP_lt
      linarith
    have h2NP_pos : 0 < 2 * (N : ℝ) * P := by positivity
    have hW_pos : 0 < W := Real.log_pos ((one_lt_div h2NP_pos).mpr h2NP_lt1)

    have hr_lam : Real.log (lamVec wp' wq' r) ≤ -W := by
      have hlr_pos : 0 < lamVec wp' wq' r := div_pos (hwp' r) (hwq' r)
      have hlr : lamVec wp' wq' r ≤ 2 * (N : ℝ) * P := by
        unfold lamVec; rw [hr_wp, hr_wq, div_le_iff₀ (hwq i_q)]
        have h1 : (1 / (N : ℝ)) * (2 * (N : ℝ) * P) = 2 * P := by
          field_simp [ne_of_gt hN_pos]
        have h2 : (1 / (N : ℝ)) * (2 * (N : ℝ) * P) ≤ wq i_q * (2 * (N : ℝ) * P) :=
          mul_le_mul_of_nonneg_right hiq_q (le_of_lt h2NP_pos)
        linarith
      have hlog := Real.log_le_log hlr_pos hlr
      have hnegW : -W = Real.log (2 * (N : ℝ) * P) := by
        simp only [W, one_div, Real.log_inv, neg_neg]
      rwa [hnegW]
    have ht_lam : W ≤ Real.log (lamVec wp' wq' t) := by
      have hlt : 1 / (2 * (N : ℝ) * P) ≤ lamVec wp' wq' t := by
        unfold lamVec; rw [ht_wp, ht_wq, le_div_iff₀ (hwq i_p), div_mul_eq_mul_div,
          div_le_iff₀ h2NP_pos]
        have h1 : wq i_p * (N : ℝ) ≤ (2 * P) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hip_q (le_of_lt hN_pos)
        have h2 : 1 ≤ wp i_p * (N : ℝ) := (div_le_iff₀ hN_pos).mp hip_p
        nlinarith
      exact Real.log_le_log (div_pos one_pos h2NP_pos) hlt

    obtain ⟨_, hD_le, hrg_le, hDelta_nonneg⟩ :=
      deficit_cutLoss_and_rank_bound hq0 hqp hp1 hnN hirr' hwp' hwq' hinv_p' hinv_q' hsort'
        hr_lam ht_lam hW_pos
    change ∑ k ∈ Finset.range (n - 1), cutLoss p q wp' wq' k ≤ Delta_star at hD_le
    change (r.val : ℝ) * g ≤ Delta_star at hrg_le
    change 0 ≤ Delta_star at hDelta_nonneg

    refine solve_deficit_to_error_bound hq0 hqp hp1 hN hP_pos ?_
    change W ≤ (3 / 8 : ℝ) * g * (N : ℝ) + g + 8 * C + 2 * C * A * Delta_star
    have he_pos := E_rand_pos hq0 hqp hp1
    have hg_pos : 0 < g := by linarith
    have hC_pos : 0 < C := neg_log_minParam_pos hq0 hqp hp1
    have htau_pos := tau_pos hq0 hqp hp1
    have hA_pos : 0 < A := by positivity
    obtain ⟨hdel0, hdel_le⟩ := deltaVal_bounds hq0 hqp hp1
    change deltaVal p q ≤ g / 8 at hdel_le
    have hB_le := block_count_bound hq0 hqp hp1 hirr' hwp' hwq' hinv_p' hinv_q' hsort'
    have hbid_le : ((blockId (regCutBool p q wp' wq') (n - 1) : ℕ) : ℝ) ≤
        2 + (3 / tau p q) * Delta_star := by
      have h1 : ((blockId (regCutBool p q wp' wq') (n - 1) + 1 : ℕ) : ℝ) =
          ((blockId (regCutBool p q wp' wq') (n - 1) : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [h1] at hB_le
      have h2 := mul_le_mul_of_nonneg_left hD_le (by positivity : 0 ≤ 3 / tau p q)
      linarith
    have hnm1_le_N : ((n - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : n - 1 ≤ N)

    by_cases hq_side : 1 / 2 ≤ q
    · have htrans := oneSided_first_crossing_transport hq_side hqp hp1 hirr' hwp' hwq'
        hinv_p' hinv_q' hsort' r t
      change Real.log (wq' r) - ((n - 1 : ℕ) : ℝ) * deltaVal p q -
        ((blockId (regCutBool p q wp' wq') (n - 1) + r.val : ℕ) : ℝ) * C ≤
        Real.log (wq' t) at htrans
      have hr_div : (r.val : ℝ) ≤ Delta_star / g := (le_div_iff₀ hg_pos).mpr hrg_le
      have hsum_bid : ((blockId (regCutBool p q wp' wq') (n - 1) + r.val : ℕ) : ℝ) ≤
          4 + A * Delta_star := by
        push_cast
        have hA_eq : (3 / tau p q) * Delta_star + Delta_star / g = A * Delta_star := by
          dsimp [A]; ring
        linarith
      have hlog_r : Real.log (1 / (N : ℝ)) ≤ Real.log (wq' r) := by
        rw [hr_wq]; exact Real.log_le_log (div_pos one_pos hN_pos) hiq_q
      have hlog_t : Real.log (wq' t) ≤ Real.log (2 * P) := by
        rw [ht_wq]; exact Real.log_le_log (hwq i_p) hip_q
      have hW_ident : W = Real.log (1 / (N : ℝ)) - Real.log (2 * P) := by
        simp only [W]
        rw [Real.log_div one_ne_zero (ne_of_gt h2NP_pos),
          Real.log_div one_ne_zero (ne_of_gt hN_pos),
          Real.log_mul (by positivity) (ne_of_gt hP_pos),
          Real.log_mul two_ne_zero (ne_of_gt hN_pos),
          Real.log_mul two_ne_zero (ne_of_gt hP_pos)]
        ring
      have h1 : ((n - 1 : ℕ) : ℝ) * deltaVal p q ≤ (N : ℝ) * deltaVal p q :=
        mul_le_mul_of_nonneg_right hnm1_le_N hdel0
      have h2 : ((blockId (regCutBool p q wp' wq') (n - 1) + r.val : ℕ) : ℝ) * C ≤
          4 * C + C * A * Delta_star := by
        have := mul_le_mul_of_nonneg_right hsum_bid (le_of_lt hC_pos)
        linarith
      have h3 : (N : ℝ) * deltaVal p q ≤ (1 / 8 : ℝ) * (g * (N : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hdel_le (le_of_lt hN_pos)
        linarith
      have hgN_pos : 0 < g * (N : ℝ) := mul_pos hg_pos hN_pos
      have hCA_nonneg : 0 ≤ C * A * Delta_star := by positivity
      linarith
    · have hq_lt_half : q < 1 / 2 := lt_of_not_ge hq_side
      obtain ⟨hrho0, hrho1, _, _⟩ := rhoParam_props hq0 hq_lt_half hp_half hp1
      have hpsi_h : 0 ≤ psiVec p q wp' wq' h := by
        unfold psiVec
        have h1 : 0 ≤ Real.log (wp' h) := Real.log_nonneg (hh_wp ▸ hih_p)
        have h2 : 0 ≤ Real.log (wq' h) := Real.log_nonneg (hh_wq ▸ hih_q)
        nlinarith
      have htr_r := psiVec_global_transport hq0 hq_lt_half hp_half hp1 hirr' hwp' hwq'
        hinv_p' hinv_q' hsort' h r
      have htr_t := psiVec_global_transport hq0 hq_lt_half hp_half hp1 hirr' hwp' hwq'
        hinv_p' hinv_q' hsort' h t
      change psiVec p q wp' wq' h - ((n - 1 : ℕ) : ℝ) * deltaVal p q -
        ((blockId (regCutBool p q wp' wq') (n - 1) : ℕ) : ℝ) * C ≤ psiVec p q wp' wq' r at htr_r
      change psiVec p q wp' wq' h - ((n - 1 : ℕ) : ℝ) * deltaVal p q -
        ((blockId (regCutBool p q wp' wq') (n - 1) : ℕ) : ℝ) * C ≤ psiVec p q wp' wq' t at htr_t
      have hpsi_r_le : psiVec p q wp' wq' r ≤ rhoParam p q * Real.log (2 * P) := by
        unfold psiVec
        have h1 : Real.log (wp' r) ≤ Real.log (2 * P) :=
          Real.log_le_log (hwp' r) (hr_wp ▸ hiq_p)
        have h2 : Real.log (wq' r) ≤ 0 := Real.log_nonpos (le_of_lt (hwq' r)) (hr_wq ▸ hiq_q1)
        have hm1 := mul_le_mul_of_nonneg_left h1 (le_of_lt hrho0)
        have hm2 := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 - rhoParam p q) h2
        linarith
      have hpsi_t_le : psiVec p q wp' wq' t ≤ (1 - rhoParam p q) * Real.log (2 * P) := by
        unfold psiVec
        have h1 : Real.log (wp' t) ≤ 0 := Real.log_nonpos (le_of_lt (hwp' t)) (ht_wp ▸ hip_p1)
        have h2 : Real.log (wq' t) ≤ Real.log (2 * P) :=
          Real.log_le_log (hwq' t) (ht_wq ▸ hip_q)
        have hm1 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hrho0) h1
        have hm2 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - rhoParam p q)
        linarith
      have hW_le_neg2P : W ≤ -Real.log (2 * P) := by
        have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN_ge1
        have hW_eq : W = -Real.log (N : ℝ) - Real.log (2 * P) := by
          simp only [W]
          rw [Real.log_div one_ne_zero (ne_of_gt h2NP_pos), Real.log_one,
            show 2 * (N : ℝ) * P = (N : ℝ) * (2 * P) by ring,
            Real.log_mul (ne_of_gt hN_pos) (by positivity)]
          ring
        linarith
      have hbid4 : ((blockId (regCutBool p q wp' wq') (n - 1) : ℕ) : ℝ) ≤
          4 + A * Delta_star := by
        have hleA : 3 / tau p q ≤ A := by
          dsimp [A]; linarith [div_pos one_pos hg_pos]
        have := mul_le_mul_of_nonneg_right hleA hDelta_nonneg
        linarith
      have h1 : ((n - 1 : ℕ) : ℝ) * deltaVal p q ≤ (N : ℝ) * deltaVal p q :=
        mul_le_mul_of_nonneg_right hnm1_le_N hdel0
      have h2 : ((blockId (regCutBool p q wp' wq') (n - 1) : ℕ) : ℝ) * C ≤
          4 * C + C * A * Delta_star := by
        have := mul_le_mul_of_nonneg_right hbid4 (le_of_lt hC_pos)
        linarith
      have h3 : (N : ℝ) * deltaVal p q ≤ (1 / 8 : ℝ) * (g * (N : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hdel_le (le_of_lt hN_pos)
        linarith
      have hgN_pos : 0 < g * (N : ℝ) := mul_pos hg_pos hN_pos
      have hCA_nonneg : 0 ≤ C * A * Delta_star := by positivity
      have hsum_psi : psiVec p q wp' wq' r + psiVec p q wp' wq' t ≤ Real.log (2 * P) := by
        linarith
      linarith

/-! ### Bit-Flip Symmetry `(p, q) ↦ (1 - q, 1 - p)` -/

def flipMachine {n : ℕ} (f : DetMachine n) : DetMachine n :=
  fun i b => f i (!b)

lemma stepDist_flip {n : ℕ} (f : DetMachine n) (θ : ℝ) (w : Fin n → ℝ) :
    stepDist (flipMachine f) (1 - θ) w = stepDist f θ w := by
  ext j
  unfold stepDist flipMachine
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have : 1 - (1 - θ) = θ := by ring
  simp only [Bool.not_true, Bool.not_false, this]
  ring

lemma isIrreducible_flip {n : ℕ} {f : DetMachine n} (hirr : IsIrreducible f) :
    IsIrreducible (flipMachine f) := by
  intro u v
  have h := hirr u v
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail mid c _ hstep ih =>
    refine Relation.ReflTransGen.tail ih ?_
    unfold flipMachine
    rcases hstep with h1 | h0
    · right; simpa using h1
    · left; simpa using h0

theorem absorbing_reset_core_bound {n N : ℕ} {f : DetMachine n} {p q P : ℝ}
    {wp wq : Fin n → ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hN : 1 ≤ N) (hn1 : 1 ≤ n) (hnN : n ≤ N)
    (hirr : IsIrreducible f)
    (hwp : ∀ i, 0 < wp i) (hwq : ∀ i, 0 < wq i)
    (hinv_p : stepDist f p wp = wp) (hinv_q : stepDist f q wq = wq)
    {i_q i_p i_h : Fin n}
    (hiq_q : 1 / (N : ℝ) ≤ wq i_q) (hiq_q1 : wq i_q ≤ 1) (hiq_p : wp i_q ≤ 2 * P)
    (hip_p : 1 / (N : ℝ) ≤ wp i_p) (hip_p1 : wp i_p ≤ 1) (hip_q : wq i_p ≤ 2 * P)
    (hih_p : 1 ≤ wp i_h) (hih_q : 1 ≤ wq i_h) :
    (c0_const p q / (N : ℝ)) * Real.exp (-(E_rand p q - eta p q) * (N : ℝ)) ≤ P := by
  by_cases hp_half : 1 / 2 < p
  · exact absorbing_core_gt_half hq0 hqp hp1 hp_half hN hn1 hnN hirr hwp hwq hinv_p hinv_q
      hiq_q hiq_q1 hiq_p hip_p hip_p1 hip_q hih_p hih_q
  · have hp_le : p ≤ 1 / 2 := le_of_not_gt hp_half
    have hq'_pos : 0 < 1 - p := by linarith
    have hq'p' : 1 - p < 1 - q := by linarith
    have hp'1 : 1 - q < 1 := by linarith
    have hp'_half : 1 / 2 < 1 - q := by linarith
    have hinv1 : stepDist (flipMachine f) (1 - q) wq = wq := by
      rw [stepDist_flip]; exact hinv_q
    have hinv2 : stepDist (flipMachine f) (1 - p) wp = wp := by
      rw [stepDist_flip]; exact hinv_p
    have hflip := absorbing_core_gt_half hq'_pos hq'p' hp'1 hp'_half hN hn1 hnN
      (isIrreducible_flip hirr) hwq hwp hinv1 hinv2
      hip_p hip_p1 hip_q hiq_q hiq_q1 hiq_p hih_q hih_p
    rwa [c0_const_symm, E_rand_symm, eta_symm] at hflip

/-! ### Core Bound 2: Irreducible Stationary System (All `0 < q < p < 1`) -/

lemma stationary_strict_pos_of_irreducible {N : ℕ} {f : DetMachine N} {θ : ℝ}
    {μ : Fin N → ℝ} (hirr : IsIrreducible f)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hstat : IsStationary f θ μ) :
    ∀ j : Fin N, 0 < μ j := by
  rcases hstat with ⟨hnonneg, hsum1, hinv⟩
  have hex : ∃ i₀ : Fin N, 0 < μ i₀ := by
    by_contra hno
    have hall0 : ∀ i : Fin N, μ i = 0 := fun i =>
      le_antisymm (le_of_not_gt (fun h => hno ⟨i, h⟩)) (hnonneg i)
    have hs0 : ∑ i : Fin N, μ i = 0 := Finset.sum_eq_zero (fun i _ => hall0 i)
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  intro j
  have hm_pos : 0 < min θ (1 - θ) := lt_min hθ0 (by linarith)
  have hreach := hirr i₀ j
  induction hreach with
  | refl => exact hi₀
  | @tail mid c _ hstep ih =>
    have hedge := edge_mass_lower hinv hnonneg (le_of_lt hθ0) (le_of_lt hθ1) hstep
    exact lt_of_lt_of_le (mul_pos hm_pos ih) hedge

lemma exists_ge_one_div_card {N : ℕ} (hN : 1 ≤ N) {μ : Fin N → ℝ}
    (hsum : ∑ i : Fin N, μ i = 1) :
    ∃ i : Fin N, 1 / (N : ℝ) ≤ μ i := by
  by_contra hno
  have hall : ∀ i ∈ (Finset.univ : Finset (Fin N)), μ i < 1 / (N : ℝ) :=
    fun i _ => lt_of_not_ge (fun h => hno ⟨i, h⟩)
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  have hlt := Finset.sum_lt_sum_of_nonempty hne hall
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  rw [hsum, mul_one_div_cancel (ne_of_gt hN_pos)] at hlt
  exact lt_irrefl 1 hlt

lemma irreducible_core_gt_half {N : ℕ} {f : DetMachine N} {p q : ℝ}
    {μp μq : Fin N → ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) (hp_half : 1 / 2 < p)
    (hN : 1 ≤ N) (hirr : IsIrreducible f)
    (hstat_p : IsStationary f p μp) (hstat_q : IsStationary f q μq) :
    (c0_const p q / (N : ℝ)) * Real.exp (-(E_rand p q - eta p q) * (N : ℝ)) ≤
      optStatError μp μq := by
  set P := optStatError μp μq
  by_cases hP_large : 1 / (2 * (N : ℝ)) ≤ P
  · exact trivial_large_error_bound hq0 hqp hp1 hN hP_large
  · have hP_lt : P < 1 / (2 * (N : ℝ)) := lt_of_not_ge hP_large
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have h2NP_lt1 : 2 * (N : ℝ) * P < 1 := by
      have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (N : ℝ))).mp hP_lt
      linarith
    have h2P_lt_invN : 2 * P < 1 / (N : ℝ) := by
      rw [lt_div_iff₀ hN_pos]
      linarith
    have hp0 : 0 < p := lt_trans hq0 hqp
    have hwp : ∀ i, 0 < μp i := stationary_strict_pos_of_irreducible hirr hp0 hp1 hstat_p
    have hwq : ∀ i, 0 < μq i :=
      stationary_strict_pos_of_irreducible hirr hq0 (lt_trans hqp hp1) hstat_q
    have hmin_le_2P : ∀ i : Fin N, min (μp i) (μq i) ≤ 2 * P := by
      intro i
      have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin N)), 0 ≤ min (μp j) (μq j) :=
        fun j _ => le_min (le_of_lt (hwp j)) (le_of_lt (hwq j))
      have hs := Finset.single_le_sum hnonneg (Finset.mem_univ i)
      dsimp [P, optStatError]
      linarith
    obtain ⟨i_q, hiq_q⟩ := exists_ge_one_div_card hN hstat_q.2.1
    obtain ⟨i_p, hip_p⟩ := exists_ge_one_div_card hN hstat_p.2.1
    have hiq_p : μp i_q ≤ 2 * P := by
      have hm := hmin_le_2P i_q
      rcases min_cases (μp i_q) (μq i_q) with ⟨h, _⟩ | ⟨h, _⟩
      · rwa [h] at hm
      · rw [h] at hm; linarith
    have hip_q : μq i_p ≤ 2 * P := by
      have hm := hmin_le_2P i_p
      rcases min_cases (μp i_p) (μq i_p) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [h] at hm; linarith
      · rwa [h] at hm
    have hP_pos : 0 < P := by linarith [hwp i_q]

    set σ := sortPerm μp μq
    set f' := permMachine σ f
    set wp' := permVec σ μp
    set wq' := permVec σ μq
    have hirr' : IsIrreducible f' := isIrreducible_perm σ hirr
    have hwp' : ∀ i, 0 < wp' i := fun i => hwp (σ i)
    have hwq' : ∀ i, 0 < wq' i := fun i => hwq (σ i)
    have hinv_p' : stepDist f' p wp' = wp' := by
      rw [stepDist_perm]; dsimp [wp', permVec]; simp [hstat_p.2.2]
    have hinv_q' : stepDist f' q wq' = wq' := by
      rw [stepDist_perm]; dsimp [wq', permVec]; simp [hstat_q.2.2]
    have hsort' : Monotone (lamVec wp' wq') := monotone_lamVec_perm μp μq
    set r : Fin N := σ.symm i_q
    set t : Fin N := σ.symm i_p
    have hr_wq : wq' r = μq i_q := by simp [wq', permVec, r]
    have hr_wp : wp' r = μp i_q := by simp [wp', permVec, r]
    have ht_wp : wp' t = μp i_p := by simp [wp', permVec, t]
    have ht_wq : wq' t = μq i_p := by simp [wq', permVec, t]

    set g := 2 * E_rand p q
    set C := -Real.log (minParam p q)
    set A := 3 / tau p q + 1 / g
    set W := Real.log (1 / (2 * (N : ℝ) * P))
    set Delta_star := ((N - 1 : ℕ) : ℝ) * g - 2 * W
    have h2NP_pos : 0 < 2 * (N : ℝ) * P := by positivity
    have hW_pos : 0 < W := Real.log_pos ((one_lt_div h2NP_pos).mpr h2NP_lt1)

    have hlr_pos : 0 < lamVec wp' wq' r := div_pos (hwp' r) (hwq' r)
    have hlt_pos : 0 < lamVec wp' wq' t := div_pos (hwp' t) (hwq' t)

    have hr_lam : Real.log (lamVec wp' wq' r) ≤ -W := by
      have hlr : lamVec wp' wq' r ≤ 2 * (N : ℝ) * P := by
        unfold lamVec; rw [hr_wp, hr_wq, div_le_iff₀ (hwq i_q)]
        have h1 : (1 / (N : ℝ)) * (2 * (N : ℝ) * P) = 2 * P := by
          field_simp [ne_of_gt hN_pos]
        have h2 : (1 / (N : ℝ)) * (2 * (N : ℝ) * P) ≤ μq i_q * (2 * (N : ℝ) * P) :=
          mul_le_mul_of_nonneg_right hiq_q (le_of_lt h2NP_pos)
        linarith
      have hlog := Real.log_le_log hlr_pos hlr
      have hnegW : -W = Real.log (2 * (N : ℝ) * P) := by
        simp only [W, one_div, Real.log_inv, neg_neg]
      rwa [hnegW]
    have ht_lam : W ≤ Real.log (lamVec wp' wq' t) := by
      have hlt : 1 / (2 * (N : ℝ) * P) ≤ lamVec wp' wq' t := by
        unfold lamVec; rw [ht_wp, ht_wq, le_div_iff₀ (hwq i_p), div_mul_eq_mul_div,
          div_le_iff₀ h2NP_pos]
        have h1 : μq i_p * (N : ℝ) ≤ (2 * P) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hip_q (le_of_lt hN_pos)
        have h2 : 1 ≤ μp i_p * (N : ℝ) := (div_le_iff₀ hN_pos).mp hip_p
        nlinarith
      exact Real.log_le_log (div_pos one_pos h2NP_pos) hlt

    obtain ⟨hrt, hD_le, hrg_le, hDelta_nonneg⟩ :=
      deficit_cutLoss_and_rank_bound hq0 hqp hp1 le_rfl hirr' hwp' hwq' hinv_p' hinv_q' hsort'
        hr_lam ht_lam hW_pos
    change ∑ k ∈ Finset.range (N - 1), cutLoss p q wp' wq' k ≤ Delta_star at hD_le
    change (r.val : ℝ) * g ≤ Delta_star at hrg_le
    change 0 ≤ Delta_star at hDelta_nonneg

    refine solve_deficit_to_error_bound hq0 hqp hp1 hN hP_pos ?_
    change W ≤ (3 / 8 : ℝ) * g * (N : ℝ) + g + 8 * C + 2 * C * A * Delta_star
    have he_pos := E_rand_pos hq0 hqp hp1
    have hg_pos : 0 < g := by linarith
    have hC_pos : 0 < C := neg_log_minParam_pos hq0 hqp hp1
    have htau_pos := tau_pos hq0 hqp hp1
    have hA_pos : 0 < A := by positivity
    obtain ⟨hdel0, hdel_le⟩ := deltaVal_bounds hq0 hqp hp1
    change deltaVal p q ≤ g / 8 at hdel_le
    have hB_le := block_count_bound hq0 hqp hp1 hirr' hwp' hwq' hinv_p' hinv_q' hsort'
    have hbid_le : ((blockId (regCutBool p q wp' wq') (N - 1) : ℕ) : ℝ) ≤
        2 + (3 / tau p q) * Delta_star := by
      have h1 : ((blockId (regCutBool p q wp' wq') (N - 1) + 1 : ℕ) : ℝ) =
          ((blockId (regCutBool p q wp' wq') (N - 1) : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [h1] at hB_le
      have h2 := mul_le_mul_of_nonneg_left hD_le (by positivity : 0 ≤ 3 / tau p q)
      linarith
    have hNm1_le_N : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : N - 1 ≤ N)

    by_cases hq_side : 1 / 2 ≤ q
    · have htrans := oneSided_first_crossing_transport hq_side hqp hp1 hirr' hwp' hwq'
        hinv_p' hinv_q' hsort' r t
      change Real.log (wq' r) - ((N - 1 : ℕ) : ℝ) * deltaVal p q -
        ((blockId (regCutBool p q wp' wq') (N - 1) + r.val : ℕ) : ℝ) * C ≤
        Real.log (wq' t) at htrans
      have hr_div : (r.val : ℝ) ≤ Delta_star / g := (le_div_iff₀ hg_pos).mpr hrg_le
      have hsum_bid : ((blockId (regCutBool p q wp' wq') (N - 1) + r.val : ℕ) : ℝ) ≤
          4 + A * Delta_star := by
        push_cast
        have hA_eq : (3 / tau p q) * Delta_star + Delta_star / g = A * Delta_star := by
          dsimp [A]; ring
        linarith
      have hlog_r : Real.log (1 / (N : ℝ)) ≤ Real.log (wq' r) := by
        rw [hr_wq]; exact Real.log_le_log (div_pos one_pos hN_pos) hiq_q
      have hlog_t : Real.log (wq' t) ≤ Real.log (2 * P) := by
        rw [ht_wq]; exact Real.log_le_log (hwq i_p) hip_q
      have hW_ident : W = Real.log (1 / (N : ℝ)) - Real.log (2 * P) := by
        simp only [W]
        rw [Real.log_div one_ne_zero (ne_of_gt h2NP_pos),
          Real.log_div one_ne_zero (ne_of_gt hN_pos),
          Real.log_mul (by positivity) (ne_of_gt hP_pos),
          Real.log_mul two_ne_zero (ne_of_gt hN_pos),
          Real.log_mul two_ne_zero (ne_of_gt hP_pos)]
        ring
      have h1 : ((N - 1 : ℕ) : ℝ) * deltaVal p q ≤ (N : ℝ) * deltaVal p q :=
        mul_le_mul_of_nonneg_right hNm1_le_N hdel0
      have h2 : ((blockId (regCutBool p q wp' wq') (N - 1) + r.val : ℕ) : ℝ) * C ≤
          4 * C + C * A * Delta_star := by
        have := mul_le_mul_of_nonneg_right hsum_bid (le_of_lt hC_pos)
        linarith
      have h3 : (N : ℝ) * deltaVal p q ≤ (1 / 8 : ℝ) * (g * (N : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hdel_le (le_of_lt hN_pos)
        linarith
      have hgN_pos : 0 < g * (N : ℝ) := mul_pos hg_pos hN_pos
      have hCA_nonneg : 0 ≤ C * A * Delta_star := by positivity
      linarith
    · classical
      have hq_lt_half : q < 1 / 2 := lt_of_not_ge hq_side
      obtain ⟨hrho0, hrho1, _, _⟩ := rhoParam_props hq0 hq_lt_half hp_half hp1
      set LowLam := (Finset.univ : Finset (Fin N)).filter (fun i => lamVec wp' wq' i ≤ 1)
      have hr_lam_le1 : lamVec wp' wq' r ≤ 1 := by
        have hexp := Real.exp_le_exp.mpr hr_lam
        rw [Real.exp_log hlr_pos] at hexp
        exact le_trans hexp (by rw [Real.exp_le_one_iff]; linarith)
      have ht_lam_gt1 : 1 < lamVec wp' wq' t := by
        have hexp := Real.exp_lt_exp.mpr (lt_of_lt_of_le hW_pos ht_lam)
        rwa [Real.exp_zero, Real.exp_log hlt_pos] at hexp
      have hLow_ne : LowLam.Nonempty :=
        ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_lam_le1⟩⟩
      set k := LowLam.max' hLow_ne
      have hk_lam_le1 : lamVec wp' wq' k ≤ 1 :=
        (Finset.mem_filter.mp (Finset.max'_mem LowLam hLow_ne)).2
      have hk_lt_t : k < t := by
        by_contra hnot
        have htk : t ≤ k := le_of_not_gt hnot
        have htl : lamVec wp' wq' t ≤ 1 := le_trans (hsort' htk) hk_lam_le1
        linarith
      have hk_succ_lt : k.val + 1 < N := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hk_lt_t) t.isLt
      set kp1 : Fin N := ⟨k.val + 1, hk_succ_lt⟩
      have hkp1_gt1 : 1 < lamVec wp' wq' kp1 := by
        by_contra hnot
        have hle1 : lamVec wp' wq' kp1 ≤ 1 := le_of_not_gt hnot
        have hmem : kp1 ∈ LowLam := Finset.mem_filter.mpr ⟨Finset.mem_univ kp1, hle1⟩
        have hle_max : kp1 ≤ k := Finset.le_max' LowLam kp1 hmem
        change k.val + 1 ≤ k.val at hle_max
        omega
      have hk_pos : 0 < lamVec wp' wq' k := div_pos (hwp' k) (hwq' k)
      have hkp1_pos : 0 < lamVec wp' wq' kp1 := div_pos (hwp' kp1) (hwq' kp1)
      have hk_log_gt : -g < Real.log (lamVec wp' wq' k) := by
        have hcut := (cutLoss_bounds hq0 hqp hp1 hirr' hwp' hwq' hinv_p' hinv_q' hsort' k.val).1
        unfold cutLoss at hcut
        simp only [hk_succ_lt, ↓reduceDIte] at hcut
        have hk_eta : (⟨k.val, Nat.lt_of_succ_lt hk_succ_lt⟩ : Fin N) = k := Fin.eta k _
        change 0 ≤ g - Real.log (lamVec wp' wq' kp1 / lamVec wp' wq' ⟨k.val, _⟩) at hcut
        rw [hk_eta, Real.log_div (ne_of_gt hkp1_pos) (ne_of_gt hk_pos)] at hcut
        have hlog_kp1 : 0 < Real.log (lamVec wp' wq' kp1) := Real.log_pos hkp1_gt1
        linarith
      have hk_wp_le_2P : wp' k ≤ 2 * P := by
        have hwp_le_wq : wp' k ≤ wq' k := (div_le_one (hwq' k)).mp hk_lam_le1
        have hmin_eq : min (μp (σ k)) (μq (σ k)) = wp' k := min_eq_left hwp_le_wq
        rw [← hmin_eq]
        exact hmin_le_2P (σ k)
      have hpsi_k_upper : psiVec p q wp' wq' k ≤ Real.log (2 * P) + g := by
        have hident : psiVec p q wp' wq' k =
            Real.log (wp' k) - (1 - rhoParam p q) * Real.log (lamVec wp' wq' k) := by
          unfold psiVec lamVec
          rw [Real.log_div (ne_of_gt (hwp' k)) (ne_of_gt (hwq' k))]
          ring
        have hlog_wpk : Real.log (wp' k) ≤ Real.log (2 * P) :=
          Real.log_le_log (hwp' k) hk_wp_le_2P
        have hterm : -(1 - rhoParam p q) * Real.log (lamVec wp' wq' k) ≤
            (1 - rhoParam p q) * g := by
          have : -Real.log (lamVec wp' wq' k) ≤ g := by linarith
          have hm := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ 1 - rhoParam p q)
          linarith
        have hrg_le_g : (1 - rhoParam p q) * g ≤ g := by nlinarith
        rw [hident]; linarith

      set x := -Real.log (lamVec wp' wq' r)
      set y := Real.log (lamVec wp' wq' t)
      have hx_pos : 0 < x := by linarith
      have hy_pos : 0 < y := by linarith
      have hxy_le : x + y ≤ (N : ℝ) * g := by
        have htel := cut_loss_telescope p q hwp' hwq' (le_of_lt hrt) t.isLt
        have ht_eq : (⟨t.val, t.isLt⟩ : Fin N) = t := Fin.eta t t.isLt
        have hr_eq : (⟨r.val, Nat.lt_of_le_of_lt (le_of_lt hrt) t.isLt⟩ : Fin N) = r :=
          Fin.eta r _
        rw [ht_eq, hr_eq, Real.log_div (ne_of_gt hlt_pos) (ne_of_gt hlr_pos)] at htel
        have hxy_eq : x + y = Real.log (lamVec wp' wq' t) - Real.log (lamVec wp' wq' r) := by
          dsimp [x, y]; ring
        rw [← hxy_eq] at htel
        change x + y = ((t.val : ℝ) - (r.val : ℝ)) * g - _ at htel
        have hsum_nonneg : 0 ≤ ∑ m ∈ Finset.Ico r.val t.val, cutLoss p q wp' wq' m :=
          Finset.sum_nonneg (fun m _ =>
            (cutLoss_bounds hq0 hqp hp1 hirr' hwp' hwq' hinv_p' hinv_q' hsort' m).1)
        have ht_lt_N : (t.val : ℝ) - (r.val : ℝ) ≤ (N : ℝ) := by
          have : (t.val : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_of_lt t.isLt)
          have : (0 : ℝ) ≤ (r.val : ℝ) := Nat.cast_nonneg _
          linarith
        have hmul := mul_le_mul_of_nonneg_right ht_lt_N (le_of_lt hg_pos)
        linarith
      have hmin_xy : min (rhoParam p q * x) ((1 - rhoParam p q) * y) ≤ (N : ℝ) * g / 4 := by
        have h1 : min (rhoParam p q * x) ((1 - rhoParam p q) * y) ≤
            rhoParam p q * (1 - rhoParam p q) * (x + y) := by
          by_contra hnot
          have hgt : rhoParam p q * (1 - rhoParam p q) * (x + y) <
              min (rhoParam p q * x) ((1 - rhoParam p q) * y) := lt_of_not_ge hnot
          have ha := lt_of_lt_of_le hgt (min_le_left _ _)
          have hb := lt_of_lt_of_le hgt (min_le_right _ _)
          have hxa : (1 - rhoParam p q) * (x + y) < x :=
            lt_of_mul_lt_mul_left (by linarith) (le_of_lt hrho0)
          have hyb : rhoParam p q * (x + y) < y :=
            lt_of_mul_lt_mul_left (by linarith) (by linarith : 0 ≤ 1 - rhoParam p q)
          linarith
        have h14 : rhoParam p q * (1 - rhoParam p q) ≤ 1 / 4 := by
          have hsq : 0 ≤ (rhoParam p q - 1 / 2) ^ 2 := sq_nonneg _
          linarith
        calc min (rhoParam p q * x) ((1 - rhoParam p q) * y)
            ≤ rhoParam p q * (1 - rhoParam p q) * (x + y) := h1
          _ ≤ (1 / 4) * ((N : ℝ) * g) :=
              mul_le_mul h14 hxy_le (by positivity) (by norm_num)
          _ = (N : ℝ) * g / 4 := by ring
      have hpsi_r_low : -Real.log (N : ℝ) - rhoParam p q * x ≤ psiVec p q wp' wq' r := by
        have hident : psiVec p q wp' wq' r = Real.log (wq' r) - rhoParam p q * x := by
          dsimp [x]
          unfold psiVec lamVec
          rw [Real.log_div (ne_of_gt (hwp' r)) (ne_of_gt (hwq' r))]
          ring
        have hlog_wqr : -Real.log (N : ℝ) ≤ Real.log (wq' r) := by
          have hl := Real.log_le_log (div_pos one_pos hN_pos) (hr_wq ▸ hiq_q)
          rwa [one_div, Real.log_inv] at hl
        rw [hident]; linarith
      have hpsi_t_low : -Real.log (N : ℝ) - (1 - rhoParam p q) * y ≤ psiVec p q wp' wq' t := by
        have hident : psiVec p q wp' wq' t = Real.log (wp' t) - (1 - rhoParam p q) * y := by
          dsimp [y]
          unfold psiVec lamVec
          rw [Real.log_div (ne_of_gt (hwp' t)) (ne_of_gt (hwq' t))]
          ring
        have hlog_wpt : -Real.log (N : ℝ) ≤ Real.log (wp' t) := by
          have hl := Real.log_le_log (div_pos one_pos hN_pos) (ht_wp ▸ hip_p)
          rwa [one_div, Real.log_inv] at hl
        rw [hident]; linarith

      have hmax_psi : -Real.log (N : ℝ) - (N : ℝ) * g / 4 ≤
          max (psiVec p q wp' wq' r) (psiVec p q wp' wq' t) := by
        rcases min_cases (rhoParam p q * x) ((1 - rhoParam p q) * y) with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm] at hmin_xy
          exact le_trans (by linarith) (le_max_left _ _)
        · rw [hm] at hmin_xy
          exact le_trans (by linarith) (le_max_right _ _)

      have hpsi_k_low : max (psiVec p q wp' wq' r) (psiVec p q wp' wq' t) -
          ((N - 1 : ℕ) : ℝ) * deltaVal p q -
          ((blockId (regCutBool p q wp' wq') (N - 1) : ℕ) : ℝ) * C ≤
          psiVec p q wp' wq' k := by
        have htr_rk := psiVec_global_transport hq0 hq_lt_half hp_half hp1 hirr' hwp' hwq'
          hinv_p' hinv_q' hsort' r k
        have htr_tk := psiVec_global_transport hq0 hq_lt_half hp_half hp1 hirr' hwp' hwq'
          hinv_p' hinv_q' hsort' t k
        change psiVec p q wp' wq' r - ((N - 1 : ℕ) : ℝ) * deltaVal p q -
          ((blockId (regCutBool p q wp' wq') (N - 1) : ℕ) : ℝ) * C ≤ psiVec p q wp' wq' k at htr_rk
        change psiVec p q wp' wq' t - ((N - 1 : ℕ) : ℝ) * deltaVal p q -
          ((blockId (regCutBool p q wp' wq') (N - 1) : ℕ) : ℝ) * C ≤ psiVec p q wp' wq' k at htr_tk
        rcases max_cases (psiVec p q wp' wq' r) (psiVec p q wp' wq' t) with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm]; exact htr_rk
        · rw [hm]; exact htr_tk

      have hW_eq : W = -Real.log (N : ℝ) - Real.log (2 * P) := by
        simp only [W]
        rw [Real.log_div one_ne_zero (ne_of_gt h2NP_pos), Real.log_one,
          show 2 * (N : ℝ) * P = (N : ℝ) * (2 * P) by ring,
          Real.log_mul (ne_of_gt hN_pos) (by positivity)]
        ring
      have hbid4 : ((blockId (regCutBool p q wp' wq') (N - 1) : ℕ) : ℝ) ≤
          4 + A * Delta_star := by
        have hleA : 3 / tau p q ≤ A := by
          dsimp [A]; linarith [div_pos one_pos hg_pos]
        have := mul_le_mul_of_nonneg_right hleA hDelta_nonneg
        linarith
      have h1 : ((N - 1 : ℕ) : ℝ) * deltaVal p q ≤ (N : ℝ) * deltaVal p q :=
        mul_le_mul_of_nonneg_right hNm1_le_N hdel0
      have h2 : ((blockId (regCutBool p q wp' wq') (N - 1) : ℕ) : ℝ) * C ≤
          4 * C + C * A * Delta_star := by
        have := mul_le_mul_of_nonneg_right hbid4 (le_of_lt hC_pos)
        linarith
      have h3 : (N : ℝ) * deltaVal p q ≤ (1 / 8 : ℝ) * (g * (N : ℝ)) := by
        have := mul_le_mul_of_nonneg_right hdel_le (le_of_lt hN_pos)
        linarith
      have hgN_pos : 0 < g * (N : ℝ) := mul_pos hg_pos hN_pos
      have hCA_nonneg : 0 ≤ C * A * Delta_star := by positivity
      linarith

theorem irreducible_stationary_core_bound {N : ℕ} {f : DetMachine N} {p q : ℝ}
    {μp μq : Fin N → ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hN : 1 ≤ N) (hirr : IsIrreducible f)
    (hstat_p : IsStationary f p μp) (hstat_q : IsStationary f q μq) :
    (c0_const p q / (N : ℝ)) * Real.exp (-(E_rand p q - eta p q) * (N : ℝ)) ≤
      optStatError μp μq := by
  by_cases hp_half : 1 / 2 < p
  · exact irreducible_core_gt_half hq0 hqp hp1 hp_half hN hirr hstat_p hstat_q
  · have hp_le : p ≤ 1 / 2 := le_of_not_gt hp_half
    have hq'_pos : 0 < 1 - p := by linarith
    have hq'p' : 1 - p < 1 - q := by linarith
    have hp'1 : 1 - q < 1 := by linarith
    have hp'_half : 1 / 2 < 1 - q := by linarith
    have hstat1 : IsStationary (flipMachine f) (1 - q) μq :=
      ⟨hstat_q.1, hstat_q.2.1, by rw [stepDist_flip]; exact hstat_q.2.2⟩
    have hstat2 : IsStationary (flipMachine f) (1 - p) μp :=
      ⟨hstat_p.1, hstat_p.2.1, by rw [stepDist_flip]; exact hstat_p.2.2⟩
    have hflip := irreducible_core_gt_half hq'_pos hq'p' hp'1 hp'_half hN
      (isIrreducible_flip hirr) hstat1 hstat2
    have hopt_symm : optStatError μq μp = optStatError μp μq := by
      unfold optStatError
      congr 1
      exact Finset.sum_congr rfl (fun i _ => min_comm _ _)
    rwa [c0_const_symm, E_rand_symm, eta_symm, hopt_symm] at hflip

end HellmanCoverConverse
