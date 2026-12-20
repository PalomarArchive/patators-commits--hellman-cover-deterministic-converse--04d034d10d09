module

public import HellmanCoverConverse.MarkovChain

@[expose] public section

/-!
# General Reducible / Multi-Recurrent (`Non-Unichain`) Deterministic Converse

Formalizes Sections IX–XI of the universal non-unichain converse:
- Decomposition of the exact Cesàro limit `Pe` over reachable closed recurrent classes
  `recClasses f s₀`
- Per-class conditional stationary error bound via `irreducible_stationary_core_bound`
- Two-absorber Green-reset collapse on `↥(transReachSet f s₀) ⊕ Bool` when
  `2 ≤ (recClasses f s₀).card`, finite-horizon telescoping proof of exact Green-reset
  invariance, and hitting-error bound via `absorbing_reset_core_bound`
- Factorization `Pe ≥ 2 * P_hit * min_R P_R` and state-budget bound `(T + 2) + R_* ≤ S + 1`,
  yielding the unconditional universal finite-size and exponent converse across all
  `0 < q < p < 1` and all deterministic `S`-state machines `(f, s₀, d)`.
-/

namespace HellmanCoverConverse

set_option maxHeartbeats 400000

/-! ### Reachable Recurrent Classes andReachable Transient States -/

noncomputable def reachRecSet {S : ℕ} (f : DetMachine S) (s₀ : Fin S) : Finset (Fin S) :=
  open Classical in Finset.univ.filter (fun u => decide (Reach f s₀ u ∧ IsRec f u))

noncomputable def recClasses {S : ℕ} (f : DetMachine S) (s₀ : Fin S) :
    Finset (Finset (Fin S)) :=
  (reachRecSet f s₀).image (recClass f)

noncomputable def transReachSet {S : ℕ} (f : DetMachine S) (s₀ : Fin S) : Finset (Fin S) :=
  open Classical in Finset.univ.filter (fun u => decide (Reach f s₀ u ∧ ¬ IsRec f u))

lemma mem_reachRecSet_iff {S : ℕ} (f : DetMachine S) (s₀ u : Fin S) :
    u ∈ reachRecSet f s₀ ↔ Reach f s₀ u ∧ IsRec f u := by
  classical
  simp [reachRecSet]

lemma mem_transReachSet_iff {S : ℕ} (f : DetMachine S) (s₀ u : Fin S) :
    u ∈ transReachSet f s₀ ↔ Reach f s₀ u ∧ ¬ IsRec f u := by
  classical
  simp [transReachSet]

lemma recClasses_nonempty {S : ℕ} (f : DetMachine S) (s₀ : Fin S) :
    (recClasses f s₀).Nonempty := by
  obtain ⟨w, hsw, hw_rec⟩ := exists_rec_reachable f s₀
  exact ⟨recClass f w, Finset.mem_image.mpr ⟨w, (mem_reachRecSet_iff f s₀ w).mpr ⟨hsw, hw_rec⟩, rfl⟩⟩

lemma recClasses_props {S : ℕ} (f : DetMachine S) (s₀ : Fin S) :
    (∀ R ∈ recClasses f s₀, R.Nonempty ∧ R ⊆ reachRecSet f s₀ ∧
      (∀ u ∈ R, ∀ b, f u b ∈ R) ∧ (∀ u ∈ R, ∀ v ∈ R, Reach f u v)) ∧
    (∀ R₁ ∈ recClasses f s₀, ∀ R₂ ∈ recClasses f s₀, R₁ ≠ R₂ → Disjoint R₁ R₂) ∧
    (recClasses f s₀).biUnion id = reachRecSet f s₀ := by
  refine ⟨?_, ?_, ?_⟩
  · intro R hR
    obtain ⟨u₀, hu₀_mem, rfl⟩ := Finset.mem_image.mp hR
    obtain ⟨hreach₀, hrec₀⟩ := (mem_reachRecSet_iff f s₀ u₀).mp hu₀_mem
    refine ⟨⟨u₀, (mem_recClass_iff f u₀ u₀).mpr Relation.ReflTransGen.refl⟩, ?_, ?_, ?_⟩
    · intro v hv
      have huv := (mem_recClass_iff f u₀ v).mp hv
      exact (mem_reachRecSet_iff f s₀ v).mpr ⟨hreach₀.trans huv, (isRec_of_reach hrec₀ huv).1⟩
    · intro u hu b; exact recClass_closed hrec₀ hu b
    · intro u hu v hv
      have hu' := (mem_recClass_iff f u₀ u).mp hu
      have hv' := (mem_recClass_iff f u₀ v).mp hv
      exact (hrec₀ u hu').trans hv'
  · intro R₁ hR₁ R₂ hR₂ hne
    obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hR₁
    obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hR₂
    have hr₁ := ((mem_reachRecSet_iff f s₀ u₁).mp hu₁).2
    have hr₂ := ((mem_reachRecSet_iff f s₀ u₂).mp hu₂).2
    rcases recClass_eq_or_disjoint hr₁ hr₂ with heq | hd
    · exact absurd heq hne
    · exact hd
  · ext v
    simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨R, hR, hvR⟩
      obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hR
      obtain ⟨hreach₀, hrec₀⟩ := (mem_reachRecSet_iff f s₀ u₀).mp hu₀
      have huv := (mem_recClass_iff f u₀ v).mp hvR
      exact (mem_reachRecSet_iff f s₀ v).mpr ⟨hreach₀.trans huv, (isRec_of_reach hrec₀ huv).1⟩
    · intro hv
      exact ⟨recClass f v, Finset.mem_image.mpr ⟨v, hv, rfl⟩,
        (mem_recClass_iff f v v).mpr Relation.ReflTransGen.refl⟩

lemma sum_over_recClasses {S : ℕ} (f : DetMachine S) (s₀ : Fin S) (g : Fin S → ℝ)
    (htr0 : ∀ i ∈ transSet f, g i = 0)
    (hunr0 : ∀ i : Fin S, ¬ Reach f s₀ i → g i = 0) :
    ∑ i : Fin S, g i = ∑ R ∈ recClasses f s₀, ∑ i ∈ R, g i := by
  obtain ⟨_, hdisj, hbi⟩ := recClasses_props f s₀
  have hsub : ∑ i : Fin S, g i = ∑ i ∈ reachRecSet f s₀, g i := by
    rw [← Finset.sum_subset (Finset.subset_univ (reachRecSet f s₀))]
    intro x _ hx
    rw [mem_reachRecSet_iff] at hx
    by_cases hr : Reach f s₀ x
    · have hnot_rec : ¬ IsRec f x := fun hrec => hx ⟨hr, hrec⟩
      exact htr0 x ((mem_transSet_iff f x).mpr hnot_rec)
    · exact hunr0 x hr
  rw [hsub, ← hbi, Finset.sum_biUnion]
  · rfl
  · intro R₁ hR₁ R₂ hR₂ hne; exact hdisj R₁ hR₁ R₂ hR₂ hne

lemma hitProb_pos_of_mem_recClasses {S : ℕ} (f : DetMachine S) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (s₀ : Fin S)
    {R : Finset (Fin S)} (hR : R ∈ recClasses f s₀) :
    0 < hitProb f θ s₀ R := by
  have h0_le := le_of_lt hθ0
  have h1_le := le_of_lt hθ1
  obtain ⟨hprops, _, _⟩ := recClasses_props f s₀
  obtain ⟨_, hsub, hclosed, _⟩ := hprops R hR
  obtain ⟨u₀, hu₀_mem, rfl⟩ := Finset.mem_image.mp hR
  obtain ⟨hreach₀, _⟩ := (mem_reachRecSet_iff f s₀ u₀).mp hu₀_mem
  obtain ⟨bs, hbs⟩ := (reach_iff_exists_runBits f s₀ u₀).mp hreach₀
  have hu₀_in : u₀ ∈ recClass f u₀ := (mem_recClass_iff f u₀ u₀).mpr Relation.ReflTransGen.refl
  have hinit_nn : ∀ i : Fin S, 0 ≤ initDist s₀ i := by
    intro i; unfold initDist; split_ifs <;> norm_num
  have hpath := iterate_stepDist_runBits_lower f h0_le h1_le bs s₀ (initDist s₀) hinit_nn
  have hinit_s0 : initDist s₀ s₀ = 1 := by simp [initDist]
  rw [hinit_s0, mul_one, hbs] at hpath
  change (min θ (1 - θ)) ^ bs.length ≤ distAt f θ s₀ bs.length u₀ at hpath
  have hm_pos : 0 < (min θ (1 - θ)) ^ bs.length := pow_pos (lt_min hθ0 (by linarith)) _
  have hsum_L_pos : 0 < ∑ u ∈ recClass f u₀, distAt f θ s₀ bs.length u := by
    have hs := Finset.single_le_sum (fun u _ => distAt_nonneg f h0_le h1_le s₀ bs.length u) hu₀_in
    linarith
  have hmono : Monotone (fun t => ∑ u ∈ recClass f u₀, distAt f θ s₀ t u) := by
    refine monotone_nat_of_le_succ (fun t => ?_)
    simp_rw [distAt_succ]
    exact closed_mass_monotone f h0_le h1_le hclosed (distAt_nonneg f h0_le h1_le s₀ t)
  have hge := ge_of_tendsto (hitProb_tendsto f h0_le h1_le s₀ hclosed)
    (Filter.eventually_atTop.mpr ⟨bs.length, fun t ht => hmono ht⟩)
  linarith

/-! ### Per-Class Stationary Error Lower Bound -/

lemma per_class_error_lower {S : ℕ} {f : DetMachine S} {p q : ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) (s₀ : Fin S) (d : Fin S → Bool)
    {μp μq : Fin S → ℝ}
    (hstat_p : IsStationary f p μp) (htrp : ∀ i ∈ transSet f, μp i = 0)
    (hrec_p : ∀ u₀, IsRec f u₀ → ∑ u ∈ recClass f u₀, μp u = hitProb f p s₀ (recClass f u₀))
    (hstat_q : IsStationary f q μq) (htrq : ∀ i ∈ transSet f, μq i = 0)
    (hrec_q : ∀ u₀, IsRec f u₀ → ∑ u ∈ recClass f u₀, μq u = hitProb f q s₀ (recClass f u₀))
    {R : Finset (Fin S)} (hR : R ∈ recClasses f s₀) :
    min (hitProb f p s₀ R) (hitProb f q s₀ R) *
      ((c0_const p q / (R.card : ℝ)) * Real.exp (-(E_rand p q - eta p q) * (R.card : ℝ))) ≤
      (1 / 2 : ℝ) *
        ((∑ u ∈ R, if d u = false then μp u else 0) +
         (∑ u ∈ R, if d u = true then μq u else 0)) := by
  have hp0 : 0 < p := lt_trans hq0 hqp
  have hq1 : q < 1 := lt_trans hqp hp1
  have ha_pos := hitProb_pos_of_mem_recClasses f hp0 hp1 s₀ hR
  have hb_pos := hitProb_pos_of_mem_recClasses f hq0 hq1 s₀ hR
  obtain ⟨hprops, _, _⟩ := recClasses_props f s₀
  obtain ⟨hR_ne, _, hclosed, hsc⟩ := hprops R hR
  obtain ⟨u₀, hu₀_mem, hR_eq⟩ := Finset.mem_image.mp hR
  have hu₀_rec : IsRec f u₀ := ((mem_reachRecSet_iff f s₀ u₀).mp hu₀_mem).2
  have hsum_R_p : ∑ u ∈ R, μp u = hitProb f p s₀ R := by
    rw [← hR_eq]; exact hrec_p u₀ hu₀_rec
  have hsum_R_q : ∑ u ∈ R, μq u = hitProb f q s₀ R := by
    rw [← hR_eq]; exact hrec_q u₀ hu₀_rec
  have hcard1 : 1 ≤ R.card := Finset.card_pos.mpr hR_ne
  have hirr_sub := subMachine_irreducible hclosed hsc
  set e := R.equivFin
  set aR := hitProb f p s₀ R
  set bR := hitProb f q s₀ R
  set μp_sub : Fin R.card → ℝ := fun i => μp (e.symm i).1 / aR
  set μq_sub : Fin R.card → ℝ := fun i => μq (e.symm i).1 / bR
  have hsum_e : ∀ ν : Fin S → ℝ, ∑ i : Fin R.card, ν (e.symm i).1 = ∑ u ∈ R, ν u := by
    intro ν; rw [← Finset.sum_attach R]
    exact Equiv.sum_comp e.symm (fun u : {u // u ∈ R} => ν u.1)
  have hinv_p_raw : stepDist (subMachine f R hclosed) p (fun i => μp (e.symm i).1) =
      fun i => μp (e.symm i).1 := by
    subst hR_eq; exact subMachine_stepDist_restrict hstat_p.2.2 htrp hu₀_rec
  have hinv_q_raw : stepDist (subMachine f R hclosed) q (fun i => μq (e.symm i).1) =
      fun i => μq (e.symm i).1 := by
    subst hR_eq; exact subMachine_stepDist_restrict hstat_q.2.2 htrq hu₀_rec
  have hstat_p_sub : IsStationary (subMachine f R hclosed) p μp_sub := by
    refine ⟨fun i => div_nonneg (hstat_p.1 _) (le_of_lt ha_pos), ?_, ?_⟩
    · dsimp [μp_sub]; rw [← Finset.sum_div, hsum_e, hsum_R_p, div_self (ne_of_gt ha_pos)]
    · ext j; have hj := congr_fun hinv_p_raw j
      dsimp [μp_sub] at hj ⊢; unfold stepDist at hj ⊢
      have : ∑ i : Fin R.card, (μp (e.symm i).1 / aR) *
          ((if subMachine f R hclosed i true = j then p else 0) +
           (if subMachine f R hclosed i false = j then 1 - p else 0)) =
          (∑ i : Fin R.card, μp (e.symm i).1 *
            ((if subMachine f R hclosed i true = j then p else 0) +
             (if subMachine f R hclosed i false = j then 1 - p else 0))) / aR := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [this, hj]
  have hstat_q_sub : IsStationary (subMachine f R hclosed) q μq_sub := by
    refine ⟨fun i => div_nonneg (hstat_q.1 _) (le_of_lt hb_pos), ?_, ?_⟩
    · dsimp [μq_sub]; rw [← Finset.sum_div, hsum_e, hsum_R_q, div_self (ne_of_gt hb_pos)]
    · ext j; have hj := congr_fun hinv_q_raw j
      dsimp [μq_sub] at hj ⊢; unfold stepDist at hj ⊢
      have : ∑ i : Fin R.card, (μq (e.symm i).1 / bR) *
          ((if subMachine f R hclosed i true = j then q else 0) +
           (if subMachine f R hclosed i false = j then 1 - q else 0)) =
          (∑ i : Fin R.card, μq (e.symm i).1 *
            ((if subMachine f R hclosed i true = j then q else 0) +
             (if subMachine f R hclosed i false = j then 1 - q else 0))) / bR := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun i _ => by ring)
      rw [this, hj]
  have hcore := irreducible_stationary_core_bound hq0 hqp hp1 hcard1 hirr_sub
    hstat_p_sub hstat_q_sub
  set PR := (1 / 2 : ℝ) * (((∑ u ∈ R, if d u = false then μp u else 0) / aR) +
                           ((∑ u ∈ R, if d u = true then μq u else 0) / bR))
  have hopt_le_PR : optStatError μp_sub μq_sub ≤ PR := by
    unfold optStatError
    dsimp [PR]
    have h1 : (∑ u ∈ R, if d u = false then μp u else 0) / aR =
        ∑ i : Fin R.card, if d (e.symm i).1 = false then μp_sub i else 0 := by
      rw [← hsum_e (fun u => if d u = false then μp u else 0), Finset.sum_div]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp [μp_sub]; split_ifs <;> simp
    have h2 : (∑ u ∈ R, if d u = true then μq u else 0) / bR =
        ∑ i : Fin R.card, if d (e.symm i).1 = true then μq_sub i else 0 := by
      rw [← hsum_e (fun u => if d u = true then μq u else 0), Finset.sum_div]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      dsimp [μq_sub]; split_ifs <;> simp
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => ?_)) (by norm_num)
    cases hd : d (e.symm i).1 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact min_le_left _ _
    | true =>
      simp only [Bool.true_eq_false, ↓reduceIte, zero_add]
      exact min_le_right _ _
  have hPR_to_err : min aR bR * PR ≤
      (1 / 2 : ℝ) *
        ((∑ u ∈ R, if d u = false then μp u else 0) +
         (∑ u ∈ R, if d u = true then μq u else 0)) := by
    dsimp [PR]
    set Xp := ∑ u ∈ R, if d u = false then μp u else 0
    set Xq := ∑ u ∈ R, if d u = true then μq u else 0
    have hXp_nn : 0 ≤ Xp := Finset.sum_nonneg (fun u _ => by split_ifs <;> linarith [hstat_p.1 u])
    have hXq_nn : 0 ≤ Xq := Finset.sum_nonneg (fun u _ => by split_ifs <;> linarith [hstat_q.1 u])
    have hm_a : min aR bR * (Xp / aR) ≤ Xp := by
      calc min aR bR * (Xp / aR) ≤ aR * (Xp / aR) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (div_nonneg hXp_nn (le_of_lt ha_pos))
        _ = Xp := mul_div_cancel₀ _ (ne_of_gt ha_pos)
    have hm_b : min aR bR * (Xq / bR) ≤ Xq := by
      calc min aR bR * (Xq / bR) ≤ bR * (Xq / bR) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (div_nonneg hXq_nn (le_of_lt hb_pos))
        _ = Xq := mul_div_cancel₀ _ (ne_of_gt hb_pos)
    linarith
  have hmin_nn : 0 ≤ min aR bR := le_min (le_of_lt ha_pos) (le_of_lt hb_pos)
  exact le_trans (mul_le_mul_of_nonneg_left (le_trans hcore hopt_le_PR) hmin_nn) hPR_to_err

/-! ### Two-Absorber Green-Reset Collapse when `2 ≤ (recClasses f s₀).card` -/

lemma s0_mem_transReach_of_two_classes {S : ℕ} {f : DetMachine S} {s₀ : Fin S}
    (hcard2 : 2 ≤ (recClasses f s₀).card) :
    s₀ ∈ transReachSet f s₀ := by
  rw [mem_transReachSet_iff]
  refine ⟨Relation.ReflTransGen.refl, fun hrec => ?_⟩
  have hsub : recClasses f s₀ ⊆ {recClass f s₀} := by
    intro R hR
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hR
    obtain ⟨hsu, _⟩ := (mem_reachRecSet_iff f s₀ u).mp hu
    rw [Finset.mem_singleton]
    exact (isRec_of_reach hrec hsu).2
  have hc := Finset.card_le_card hsub
  simp only [Finset.card_singleton] at hc
  omega

lemma reach_stays_in_transReach {S : ℕ} {f : DetMachine S} {s₀ u v : Fin S}
    (hsu : Reach f s₀ u) (huv : Reach f u v) (hv_tr : v ∈ transReachSet f s₀) :
    u ∈ transReachSet f s₀ := by
  rw [mem_transReachSet_iff] at hv_tr ⊢
  refine ⟨hsu, fun hu_rec => hv_tr.2 (isRec_of_reach hu_rec huv).1⟩

lemma distAt_succ_on_transReach {S : ℕ} (f : DetMachine S) (θ : ℝ) (s₀ : Fin S)
    (t : ℕ) {u : Fin S} (hu : u ∈ transReachSet f s₀) :
    distAt f θ s₀ (t + 1) u =
      ∑ v ∈ transReachSet f s₀, distAt f θ s₀ t v *
        ((if f v true = u then θ else 0) + (if f v false = u then 1 - θ else 0)) := by
  rw [distAt_succ]
  unfold stepDist
  rw [← Finset.sum_subset (Finset.subset_univ (transReachSet f s₀))]
  intro v _ hv_not
  by_cases hrv : Reach f s₀ v
  · have hv_rec : IsRec f v := by
      by_contra hnr
      exact hv_not ((mem_transReachSet_iff f s₀ v).mpr ⟨hrv, hnr⟩)
    have hne1 : f v true ≠ u := by
      intro h
      have hu_rec : IsRec f u := h ▸ (isRec_step hv_rec true).1
      exact ((mem_transReachSet_iff f s₀ u).mp hu).2 hu_rec
    have hne0 : f v false ≠ u := by
      intro h
      have hu_rec : IsRec f u := h ▸ (isRec_step hv_rec false).1
      exact ((mem_transReachSet_iff f s₀ u).mp hu).2 hu_rec
    simp [hne1, hne0]
  · rw [distAt_eq_zero_of_not_reach f θ s₀ t hrv, zero_mul]

lemma class_mass_step_diff {S : ℕ} (f : DetMachine S) (θ : ℝ) (s₀ : Fin S)
    (t : ℕ) {R : Finset (Fin S)} (hR : R ∈ recClasses f s₀) :
    (∑ w ∈ R, distAt f θ s₀ (t + 1) w) - (∑ w ∈ R, distAt f θ s₀ t w) =
      ∑ v ∈ transReachSet f s₀, distAt f θ s₀ t v *
        ((if f v true ∈ R then θ else 0) + (if f v false ∈ R then 1 - θ else 0)) := by
  obtain ⟨hprops, hdisj, _⟩ := recClasses_props f s₀
  obtain ⟨_, hR_sub, hclosed, _⟩ := hprops R hR
  simp_rw [distAt_succ]
  unfold stepDist
  rw [Finset.sum_comm]
  have hinner : ∀ v : Fin S,
      (∑ w ∈ R, distAt f θ s₀ t v *
        ((if f v true = w then θ else 0) + (if f v false = w then 1 - θ else 0))) =
      distAt f θ s₀ t v *
        ((if f v true ∈ R then θ else 0) + (if f v false ∈ R then 1 - θ else 0)) := by
    intro v
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    have s1 : (∑ w ∈ R, if f v true = w then θ else 0) = if f v true ∈ R then θ else 0 := by
      by_cases hc : f v true ∈ R
      · simp only [hc, ↓reduceIte]; rw [Finset.sum_eq_single (f v true)]
        · simp
        · intro w _ hne; simp [Ne.symm hne]
        · intro hn; exact absurd hc hn
      · simp only [hc, ↓reduceIte]; refine Finset.sum_eq_zero (fun w hw => ?_)
        have hne : f v true ≠ w := fun h => hc (h ▸ hw)
        simp [hne]
    have s0 : (∑ w ∈ R, if f v false = w then 1 - θ else 0) =
        if f v false ∈ R then 1 - θ else 0 := by
      by_cases hc : f v false ∈ R
      · simp only [hc, ↓reduceIte]; rw [Finset.sum_eq_single (f v false)]
        · simp
        · intro w _ hne; simp [Ne.symm hne]
        · intro hn; exact absurd hc hn
      · simp only [hc, ↓reduceIte]; refine Finset.sum_eq_zero (fun w hw => ?_)
        have hne : f v false ≠ w := fun h => hc (h ▸ hw)
        simp [hne]
    rw [s1, s0]
  simp_rw [hinner]
  -- Split Fin S into R, transReachSet, and the rest (other recurrent classes or unreachable)
  have hdisj_R_tr : Disjoint R (transReachSet f s₀) := by
    rw [Finset.disjoint_left]
    intro x hxR hxtr
    have hrec_x := ((mem_reachRecSet_iff f s₀ x).mp (hR_sub hxR)).2
    exact ((mem_transReachSet_iff f s₀ x).mp hxtr).2 hrec_x
  have hsum_univ : (∑ v : Fin S, distAt f θ s₀ t v *
      ((if f v true ∈ R then θ else 0) + (if f v false ∈ R then 1 - θ else 0))) =
      (∑ v ∈ R ∪ transReachSet f s₀, distAt f θ s₀ t v *
        ((if f v true ∈ R then θ else 0) + (if f v false ∈ R then 1 - θ else 0))) := by
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    intro v _ hv_not
    rw [Finset.mem_union, not_or] at hv_not
    by_cases hrv : Reach f s₀ v
    · have hv_rec : IsRec f v := by
        by_contra hnr
        exact hv_not.2 ((mem_transReachSet_iff f s₀ v).mpr ⟨hrv, hnr⟩)
      have hv_class_mem : recClass f v ∈ recClasses f s₀ :=
        Finset.mem_image.mpr ⟨v, (mem_reachRecSet_iff f s₀ v).mpr ⟨hrv, hv_rec⟩, rfl⟩
      have hne_class : recClass f v ≠ R := by
        intro heq
        apply hv_not.1
        rw [← heq, mem_recClass_iff]
        exact Relation.ReflTransGen.refl
      have hdisj_vR : Disjoint (recClass f v) R := hdisj _ hv_class_mem R hR hne_class
      have hn1 : f v true ∉ R :=
        Finset.disjoint_left.mp hdisj_vR (isRec_step hv_rec true).2
      have hn0 : f v false ∉ R :=
        Finset.disjoint_left.mp hdisj_vR (isRec_step hv_rec false).2
      simp [hn1, hn0]
    · rw [distAt_eq_zero_of_not_reach f θ s₀ t hrv, zero_mul]
  rw [hsum_univ, Finset.sum_union hdisj_R_tr]
  have hR_keep : (∑ v ∈ R, distAt f θ s₀ t v *
      ((if f v true ∈ R then θ else 0) + (if f v false ∈ R then 1 - θ else 0))) =
      ∑ v ∈ R, distAt f θ s₀ t v := by
    refine Finset.sum_congr rfl (fun v hv => ?_)
    simp [hclosed v hv true, hclosed v hv false]
  rw [hR_keep]
  ring

lemma mem_transReach_of_reach_not_rec {S : ℕ} {f : DetMachine S} {s₀ v : Fin S}
    (hrv : Reach f s₀ v) (hrec : ¬ IsRec f v) :
    v ∈ transReachSet f s₀ :=
  (mem_transReachSet_iff f s₀ v).mpr ⟨hrv, hrec⟩

lemma reach_step_of_mem_transReach {S : ℕ} {f : DetMachine S} {s₀ u : Fin S}
    (hu : u ∈ transReachSet f s₀) (b : Bool) :
    Reach f s₀ (f u b) :=
  Relation.ReflTransGen.tail ((mem_transReachSet_iff f s₀ u).mp hu).1
    (by cases b <;> simp)

lemma two_absorber_hit_bound {S : ℕ} (hS : 1 ≤ S) {f : DetMachine S} {p q : ℝ}
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) (s₀ : Fin S)
    (hcard2 : 2 ≤ (recClasses f s₀).card)
    (hsum_hit_p : ∑ R ∈ recClasses f s₀, hitProb f p s₀ R = 1)
    (hsum_hit_q : ∑ R ∈ recClasses f s₀, hitProb f q s₀ R = 1) :
    let T := (transReachSet f s₀).card
    (c0_const p q / ((T + 2 : ℕ) : ℝ)) *
      Real.exp (-(E_rand p q - eta p q) * ((T + 2 : ℕ) : ℝ)) ≤
      (1 / 2 : ℝ) * ∑ R ∈ recClasses f s₀, min (hitProb f p s₀ R) (hitProb f q s₀ R) := by
  classical
  dsimp only
  set Tr := transReachSet f s₀
  set T := Tr.card
  set N_abs := T + 2
  set P_hit := (1 / 2 : ℝ) * ∑ R ∈ recClasses f s₀, min (hitProb f p s₀ R) (hitProb f q s₀ R)
  have hN_abs1 : 1 ≤ N_abs := by omega
  by_cases hP_large : 1 / (2 * (N_abs : ℝ)) ≤ P_hit
  · exact trivial_large_error_bound hq0 hqp hp1 hN_abs1 hP_large
  · have hP_lt : P_hit < 1 / (2 * (N_abs : ℝ)) := lt_of_not_ge hP_large
    have hs₀_tr : s₀ ∈ Tr := s0_mem_transReach_of_two_classes hcard2
    have hT1 : 1 ≤ T := Finset.card_pos.mpr ⟨s₀, hs₀_tr⟩
    have hN_ge3 : (3 : ℝ) ≤ (N_abs : ℝ) := by exact_mod_cast (by omega : 3 ≤ N_abs)
    have h2P_lt1 : 2 * P_hit < 1 / 2 := by
      have : 1 / (2 * (N_abs : ℝ)) ≤ 1 / 6 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith

    set Jp := (recClasses f s₀).filter (fun R => hitProb f q s₀ R ≤ hitProb f p s₀ R)
    set Jq := (recClasses f s₀).filter (fun R => ¬ hitProb f q s₀ R ≤ hitProb f p s₀ R)
    have hJp_Jq_union : ∀ g : Finset (Fin S) → ℝ,
        (∑ R ∈ Jp, g R) + (∑ R ∈ Jq, g R) = ∑ R ∈ recClasses f s₀, g R := fun g =>
      Finset.sum_filter_add_sum_filter_not (recClasses f s₀)
        (fun R => hitProb f q s₀ R ≤ hitProb f p s₀ R) g
    have h2P_eq : 2 * P_hit = (∑ R ∈ Jq, hitProb f p s₀ R) + (∑ R ∈ Jp, hitProb f q s₀ R) := by
      have hmin_split := (hJp_Jq_union (fun R => min (hitProb f p s₀ R) (hitProb f q s₀ R))).symm
      have hs1 : ∑ R ∈ Jp, min (hitProb f p s₀ R) (hitProb f q s₀ R) =
          ∑ R ∈ Jp, hitProb f q s₀ R :=
        Finset.sum_congr rfl (fun R hR => min_eq_right (Finset.mem_filter.mp hR).2)
      have hs2 : ∑ R ∈ Jq, min (hitProb f p s₀ R) (hitProb f q s₀ R) =
          ∑ R ∈ Jq, hitProb f p s₀ R :=
        Finset.sum_congr rfl (fun R hR =>
          min_eq_left (le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hR).2)))
      dsimp [P_hit]
      linarith
    have hp0 : 0 < p := lt_trans hq0 hqp
    have hq1 : q < 1 := lt_trans hqp hp1
    have ha_nn : ∀ R ∈ recClasses f s₀, 0 ≤ hitProb f p s₀ R :=
      fun R hR => le_of_lt (hitProb_pos_of_mem_recClasses f hp0 hp1 s₀ hR)
    have hb_nn : ∀ R ∈ recClasses f s₀, 0 ≤ hitProb f q s₀ R :=
      fun R hR => le_of_lt (hitProb_pos_of_mem_recClasses f hq0 hq1 s₀ hR)
    have hJq_a_nn : 0 ≤ ∑ R ∈ Jq, hitProb f p s₀ R :=
      Finset.sum_nonneg (fun R hR => ha_nn R (Finset.filter_subset _ _ hR))
    have hJp_b_nn : 0 ≤ ∑ R ∈ Jp, hitProb f q s₀ R :=
      Finset.sum_nonneg (fun R hR => hb_nn R (Finset.filter_subset _ _ hR))
    have hJp_a_nn : 0 ≤ ∑ R ∈ Jp, hitProb f p s₀ R :=
      Finset.sum_nonneg (fun R hR => ha_nn R (Finset.filter_subset _ _ hR))
    have hJq_b_nn : 0 ≤ ∑ R ∈ Jq, hitProb f q s₀ R :=
      Finset.sum_nonneg (fun R hR => hb_nn R (Finset.filter_subset _ _ hR))

    have hJp_ne : Jp.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hp_all := hJp_Jq_union (hitProb f p s₀)
      rw [hempty, Finset.sum_empty, zero_add, hsum_hit_p] at hp_all
      linarith
    have hJq_ne : Jq.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hq_all := hJp_Jq_union (hitProb f q s₀)
      rw [hempty, Finset.sum_empty, add_zero, hsum_hit_q] at hq_all
      linarith

    -- Build ResetType := ↥Tr ⊕ Bool and transport to Fin N_abs
    let ResetType := {u : Fin S // u ∈ Tr} ⊕ Bool
    have hcard_res : Fintype.card ResetType = N_abs := by
      dsimp [ResetType, N_abs, T]
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_bool]
    set eRes : ResetType ≃ Fin N_abs := Fintype.equivFinOfCardEq hcard_res
    let s₀_res : ResetType := Sum.inl ⟨s₀, hs₀_tr⟩
    let toRes : ∀ (v : Fin S), Reach f s₀ v → ResetType := fun v hrv =>
      if hrec : IsRec f v then
        Sum.inr (decide (recClass f v ∈ Jp))
      else
        Sum.inl ⟨v, mem_transReach_of_reach_not_rec hrv hrec⟩
    let resetTrans : ResetType → Bool → ResetType
      | Sum.inr _, _ => s₀_res
      | Sum.inl u, b => toRes (f u.1 b) (reach_step_of_mem_transReach u.2 b)
    let f_reset : DetMachine N_abs := fun i b => eRes (resetTrans (eRes.symm i) b)
    let wReset : ℝ → ResetType → ℝ := fun θ x =>
      match x with
      | Sum.inl u => greenMeasure f θ s₀ u.1
      | Sum.inr false => ∑ R ∈ Jq, hitProb f θ s₀ R
      | Sum.inr true => ∑ R ∈ Jp, hitProb f θ s₀ R
    let w_res : ℝ → Fin N_abs → ℝ := fun θ i => wReset θ (eRes.symm i)

    -- 1. Prove exact invariance stepDist f_reset θ (w_res θ) = w_res θ for θ ∈ {p, q}
    have hinv_res : ∀ θ : ℝ, 0 < θ → θ < 1 →
        (∑ R ∈ recClasses f s₀, hitProb f θ s₀ R = 1) →
        stepDist f_reset θ (w_res θ) = w_res θ := by
      intro θ hθ0 hθ1 hsum_hit1
      have h0_le := le_of_lt hθ0
      have h1_le := le_of_lt hθ1
      ext j
      set y := eRes.symm j
      have hj_eq : j = eRes y := (Equiv.apply_symm_apply eRes j).symm
      change stepDist f_reset θ (w_res θ) j = wReset θ y
      rw [hj_eq]
      unfold stepDist
      have hcomp := Equiv.sum_comp eRes.symm (fun x : ResetType =>
        wReset θ x *
          ((if eRes (resetTrans x true) = eRes y then θ else 0) +
           (if eRes (resetTrans x false) = eRes y then 1 - θ else 0)))
      dsimp [f_reset, w_res]
      rw [hcomp]
      simp_rw [eRes.apply_eq_iff_eq]
      rw [Fintype.sum_sum_type, Fintype.sum_bool]
      -- Case analysis on target y : ResetType
      rcases y with ⟨u₀, hu₀⟩ | b_abs
      · -- Target is transient state Sum.inl ⟨u₀, hu₀⟩
        have hinr_true : ((if s₀_res = Sum.inl ⟨u₀, hu₀⟩ then θ else 0) +
            (if s₀_res = Sum.inl ⟨u₀, hu₀⟩ then 1 - θ else 0)) =
            initDist s₀ u₀ := by
          dsimp [s₀_res, initDist]
          by_cases heq : u₀ = s₀
          · subst heq
            simp only [↓reduceIte]
            ring
          · have hne : (Sum.inl ⟨s₀, hs₀_tr⟩ : ResetType) ≠ Sum.inl ⟨u₀, hu₀⟩ := by
              intro h; apply heq; exact (Subtype.ext_iff.mp (Sum.inl.inj h)).symm
            simp [heq, hne]
        change (∑ x : {u // u ∈ Tr}, greenMeasure f θ s₀ x.1 *
            ((if resetTrans (Sum.inl x) true = Sum.inl ⟨u₀, hu₀⟩ then θ else 0) +
             (if resetTrans (Sum.inl x) false = Sum.inl ⟨u₀, hu₀⟩ then 1 - θ else 0))) +
          ((∑ R ∈ Jp, hitProb f θ s₀ R) *
              ((if s₀_res = Sum.inl ⟨u₀, hu₀⟩ then θ else 0) +
               (if s₀_res = Sum.inl ⟨u₀, hu₀⟩ then 1 - θ else 0)) +
           (∑ R ∈ Jq, hitProb f θ s₀ R) *
              ((if s₀_res = Sum.inl ⟨u₀, hu₀⟩ then θ else 0) +
               (if s₀_res = Sum.inl ⟨u₀, hu₀⟩ then 1 - θ else 0))) =
          greenMeasure f θ s₀ u₀
        rw [hinr_true, ← add_mul, hJp_Jq_union, hsum_hit1, one_mul]
        -- Rewrite transient sum over Tr and match finite-horizon limit K → ∞
        have htrans_match : ∀ (x : {u // u ∈ Tr}) (b : Bool),
            (resetTrans (Sum.inl x) b = Sum.inl ⟨u₀, hu₀⟩) ↔ (f x.1 b = u₀) := by
          intro x b
          dsimp [resetTrans, toRes]
          by_cases hrec_v : IsRec f (f x.1 b)
          · simp only [hrec_v, ↓reduceDIte, reduceCtorEq, false_iff]
            intro h; rw [h] at hrec_v
            exact ((mem_transReachSet_iff f s₀ u₀).mp hu₀).2 hrec_v
          · simp only [hrec_v, ↓reduceDIte]
            exact ⟨fun h => Subtype.ext_iff.mp (Sum.inl.inj h),
              fun h => congrArg Sum.inl (Subtype.ext h)⟩
        simp_rw [htrans_match]
        have hsum_tr_u0 : (∑ x : {u // u ∈ Tr}, greenMeasure f θ s₀ x.1 *
            ((if f x.1 true = u₀ then θ else 0) + (if f x.1 false = u₀ then 1 - θ else 0))) =
            ∑ v ∈ Tr, greenMeasure f θ s₀ v *
              ((if f v true = u₀ then θ else 0) + (if f v false = u₀ then 1 - θ else 0)) := by
          rw [← Finset.sum_attach Tr (fun v => greenMeasure f θ s₀ v *
            ((if f v true = u₀ then θ else 0) + (if f v false = u₀ then 1 - θ else 0)))]
          exact Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)
        rw [hsum_tr_u0]
        -- Finite-horizon identity for every K : ℕ
        have hfin_K : ∀ K : ℕ,
            (∑ v ∈ Tr, (∑ t ∈ Finset.range K, distAt f θ s₀ t v) *
              ((if f v true = u₀ then θ else 0) + (if f v false = u₀ then 1 - θ else 0))) +
              initDist s₀ u₀ =
            ∑ t ∈ Finset.range (K + 1), distAt f θ s₀ t u₀ := by
          intro K
          have hswap : (∑ v ∈ Tr, (∑ t ∈ Finset.range K, distAt f θ s₀ t v) *
              ((if f v true = u₀ then θ else 0) + (if f v false = u₀ then 1 - θ else 0))) =
              ∑ t ∈ Finset.range K, distAt f θ s₀ (t + 1) u₀ := by
            simp_rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun t _ => (distAt_succ_on_transReach f θ s₀ t hu₀).symm)
          rw [hswap, Finset.sum_range_succ', distAt_zero]
        have hu₀_tr_all : u₀ ∈ transSet f :=
          (mem_transSet_iff f u₀).mpr ((mem_transReachSet_iff f s₀ u₀).mp hu₀).2
        have ht_lhs : Filter.Tendsto
            (fun K : ℕ => (∑ v ∈ Tr, (∑ t ∈ Finset.range K, distAt f θ s₀ t v) *
              ((if f v true = u₀ then θ else 0) + (if f v false = u₀ then 1 - θ else 0))) +
              initDist s₀ u₀)
            Filter.atTop
            (nhds ((∑ v ∈ Tr, greenMeasure f θ s₀ v *
              ((if f v true = u₀ then θ else 0) + (if f v false = u₀ then 1 - θ else 0))) +
              initDist s₀ u₀)) := by
          refine (tendsto_sum_finset Tr (fun v hv => ?_)).add tendsto_const_nhds
          have hv_tr_all : v ∈ transSet f :=
            (mem_transSet_iff f v).mpr ((mem_transReachSet_iff f s₀ v).mp hv).2
          exact (greenMeasure_tendsto hS f hθ0 hθ1 s₀ hv_tr_all).mul_const _
        have ht_rhs : Filter.Tendsto
            (fun K : ℕ => ∑ t ∈ Finset.range (K + 1), distAt f θ s₀ t u₀)
            Filter.atTop (nhds (greenMeasure f θ s₀ u₀)) := by
          have hmono_s : StrictMono (fun K : ℕ => K + 1) :=
            fun a b hab => Nat.add_lt_add_right hab 1
          exact (greenMeasure_tendsto hS f hθ0 hθ1 s₀ hu₀_tr_all).comp hmono_s.tendsto_atTop
        simp_rw [hfin_K] at ht_lhs
        exact tendsto_nhds_unique ht_lhs ht_rhs
      · -- Target is absorber Sum.inr b_abs
        have hreset_ne : s₀_res ≠ Sum.inr b_abs := by dsimp [s₀_res]; simp
        set J_target : Finset (Finset (Fin S)) := if b_abs then Jp else Jq
        have hJ_sub : J_target ⊆ recClasses f s₀ := by
          dsimp [J_target]; split_ifs <;> exact Finset.filter_subset _ _
        have hw_target : wReset θ (Sum.inr b_abs) = ∑ R ∈ J_target, hitProb f θ s₀ R := by
          cases b_abs <;> rfl
        change (∑ x : {u // u ∈ Tr}, greenMeasure f θ s₀ x.1 *
            ((if resetTrans (Sum.inl x) true = Sum.inr b_abs then θ else 0) +
             (if resetTrans (Sum.inl x) false = Sum.inr b_abs then 1 - θ else 0))) +
          ((∑ R ∈ Jp, hitProb f θ s₀ R) *
              ((if s₀_res = Sum.inr b_abs then θ else 0) +
               (if s₀_res = Sum.inr b_abs then 1 - θ else 0)) +
           (∑ R ∈ Jq, hitProb f θ s₀ R) *
              ((if s₀_res = Sum.inr b_abs then θ else 0) +
               (if s₀_res = Sum.inr b_abs then 1 - θ else 0))) =
          wReset θ (Sum.inr b_abs)
        simp only [hreset_ne, ↓reduceIte, add_zero, mul_zero]
        rw [hw_target]
        -- Match indicator (resetTrans (Sum.inl x) b = Sum.inr b_abs) with ∑_{R ∈ J_target} 1_{f x b ∈ R}
        obtain ⟨hprops, hdisj, _⟩ := recClasses_props f s₀
        have hind_eq : ∀ (x : {u // u ∈ Tr}) (b : Bool) (c : ℝ),
            (if resetTrans (Sum.inl x) b = Sum.inr b_abs then c else 0) =
              ∑ R ∈ J_target, (if f x.1 b ∈ R then c else 0) := by
          intro x b c
          have hrv : Reach f s₀ (f x.1 b) :=
            Relation.ReflTransGen.tail ((mem_transReachSet_iff f s₀ x.1).mp x.2).1
              (by cases b <;> simp)
          dsimp [resetTrans, toRes]
          by_cases hrec_v : IsRec f (f x.1 b)
          · simp only [hrec_v, ↓reduceDIte]
            set Rv := recClass f (f x.1 b)
            have hRv_mem : Rv ∈ recClasses f s₀ :=
              Finset.mem_image.mpr ⟨f x.1 b, (mem_reachRecSet_iff f s₀ _).mpr ⟨hrv, hrec_v⟩, rfl⟩
            have hvin : f x.1 b ∈ Rv :=
              (mem_recClass_iff f _ _).mpr Relation.ReflTransGen.refl
            have hother : ∀ R ∈ J_target, R ≠ Rv → f x.1 b ∉ R := by
              intro R hRJ hne
              exact Finset.disjoint_left.mp (hdisj Rv hRv_mem R (hJ_sub hRJ) hne.symm) hvin
            have hcond_iff : (decide (Rv ∈ Jp) = b_abs) ↔ (Rv ∈ J_target) := by
              cases b_abs with
              | true => simp [J_target]
              | false =>
                simp only [Bool.false_eq_true, decide_eq_false_iff_not, J_target, ↓reduceIte]
                simp only [Jp, Jq, Finset.mem_filter]
                exact ⟨fun hn => ⟨hRv_mem, fun hle => hn ⟨hRv_mem, hle⟩⟩, fun h => fun hp => h.2 hp.2⟩
            by_cases hmem_J : Rv ∈ J_target
            · have hc_eq : (Sum.inr (decide (Rv ∈ Jp)) : ResetType) = Sum.inr b_abs :=
                congrArg Sum.inr (hcond_iff.mpr hmem_J)
              simp only [hc_eq, ↓reduceIte]
              rw [Finset.sum_eq_single Rv]
              · simp [hvin]
              · intro R hRJ hne; simp [hother R hRJ hne]
              · intro hn; exact absurd hmem_J hn
            · have hc_ne : ¬ ((Sum.inr (decide (Rv ∈ Jp)) : ResetType) = Sum.inr b_abs) :=
                fun h => hmem_J (hcond_iff.mp (Sum.inr.inj h))
              simp only [hc_ne, ↓reduceIte]
              refine (Finset.sum_eq_zero (fun R hRJ => ?_)).symm
              have hne : R ≠ Rv := fun h => hmem_J (h ▸ hRJ)
              simp [hother R hRJ hne]
          · simp only [hrec_v, ↓reduceDIte]
            simp only [reduceCtorEq, ↓reduceIte]
            refine (Finset.sum_eq_zero (fun R hRJ => ?_)).symm
            have hsub_R := (hprops R (hJ_sub hRJ)).2.1
            have hnot_in : f x.1 b ∉ R := fun hin =>
              hrec_v ((mem_reachRecSet_iff f s₀ _).mp (hsub_R hin)).2
            simp [hnot_in]
        have hrew_sum : (∑ x : {u // u ∈ Tr}, greenMeasure f θ s₀ x.1 *
            ((if resetTrans (Sum.inl x) true = Sum.inr b_abs then θ else 0) +
             (if resetTrans (Sum.inl x) false = Sum.inr b_abs then 1 - θ else 0))) =
            ∑ R ∈ J_target, ∑ v ∈ Tr, greenMeasure f θ s₀ v *
              ((if f v true ∈ R then θ else 0) + (if f v false ∈ R then 1 - θ else 0)) := by
          simp_rw [hind_eq, ← Finset.sum_add_distrib, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun R _ => ?_)
          rw [← Finset.sum_attach Tr (fun v => greenMeasure f θ s₀ v *
            ((if f v true ∈ R then θ else 0) + (if f v false ∈ R then 1 - θ else 0)))]
          exact Finset.sum_congr (by ext x; simp) (fun _ _ => rfl)
        rw [hrew_sum]
        refine Finset.sum_congr rfl (fun R hRJ => ?_)
        have hR_rc : R ∈ recClasses f s₀ := hJ_sub hRJ
        -- Finite-horizon telescoping for class R
        have htele : ∀ K : ℕ,
            ∑ t ∈ Finset.range K,
              ((∑ w ∈ R, distAt f θ s₀ (t + 1) w) - (∑ w ∈ R, distAt f θ s₀ t w)) =
            ∑ w ∈ R, distAt f θ s₀ K w := by
          intro K
          induction K with
          | zero =>
            simp only [Finset.range_zero, Finset.sum_empty]
            symm; refine Finset.sum_eq_zero (fun w hw => ?_)
            unfold distAt initDist; dsimp
            have hne : w ≠ s₀ := by
              intro h
              have hrec_w := ((mem_reachRecSet_iff f s₀ w).mp ((hprops R hR_rc).2.1 hw)).2
              have hrec_s0 : IsRec f s₀ := h ▸ hrec_w
              exact ((mem_transReachSet_iff f s₀ s₀).mp hs₀_tr).2 hrec_s0
            simp [hne]
          | succ m ih =>
            rw [Finset.sum_range_succ, ih]
            ring
        have hfin_R : ∀ K : ℕ,
            ∑ v ∈ Tr, (∑ t ∈ Finset.range K, distAt f θ s₀ t v) *
              ((if f v true ∈ R then θ else 0) + (if f v false ∈ R then 1 - θ else 0)) =
            ∑ w ∈ R, distAt f θ s₀ K w := by
          intro K
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          have hswap_R : (∑ t ∈ Finset.range K, ∑ v ∈ Tr, distAt f θ s₀ t v *
              ((if f v true ∈ R then θ else 0) + (if f v false ∈ R then 1 - θ else 0))) =
              ∑ t ∈ Finset.range K,
                ((∑ w ∈ R, distAt f θ s₀ (t + 1) w) - (∑ w ∈ R, distAt f θ s₀ t w)) :=
            Finset.sum_congr rfl (fun t _ => (class_mass_step_diff f θ s₀ t hR_rc).symm)
          rw [hswap_R, htele K]
        have ht_lhs : Filter.Tendsto
            (fun K : ℕ => ∑ v ∈ Tr, (∑ t ∈ Finset.range K, distAt f θ s₀ t v) *
              ((if f v true ∈ R then θ else 0) + (if f v false ∈ R then 1 - θ else 0)))
            Filter.atTop
            (nhds (∑ v ∈ Tr, greenMeasure f θ s₀ v *
              ((if f v true ∈ R then θ else 0) + (if f v false ∈ R then 1 - θ else 0)))) := by
          refine tendsto_sum_finset Tr (fun v hv => ?_)
          have hv_tr_all : v ∈ transSet f :=
            (mem_transSet_iff f v).mpr ((mem_transReachSet_iff f s₀ v).mp hv).2
          exact (greenMeasure_tendsto hS f hθ0 hθ1 s₀ hv_tr_all).mul_const _
        have ht_rhs := hitProb_tendsto f h0_le h1_le s₀ (hprops R hR_rc).2.2.1
        simp_rw [hfin_R] at ht_lhs
        exact tendsto_nhds_unique ht_lhs ht_rhs

    -- 2. Prove strong connectivity IsIrreducible f_reset
    have hreach_res_trans : ∀ (u v : Fin S) (hsu : Reach f s₀ u) (huv : Reach f u v)
        (hv_tr : v ∈ Tr),
        let hu_tr := reach_stays_in_transReach hsu huv hv_tr
        Reach f_reset (eRes (Sum.inl ⟨u, hu_tr⟩)) (eRes (Sum.inl ⟨v, hv_tr⟩)) := by
      intro u v hsu huv
      induction huv with
      | refl => intro _; exact Relation.ReflTransGen.refl
      | @tail mid c h_umid hstep ih =>
        intro hc_tr
        have hsmid : Reach f s₀ mid := hsu.trans h_umid
        have hmid_tr : mid ∈ Tr :=
          reach_stays_in_transReach hsmid (Relation.ReflTransGen.single hstep) hc_tr
        refine Relation.ReflTransGen.tail (ih hmid_tr) ?_
        have hstep_res : ∀ b : Bool, f mid b = c →
            f_reset (eRes (Sum.inl ⟨mid, hmid_tr⟩)) b = eRes (Sum.inl ⟨c, hc_tr⟩) := by
          intro b hfb
          dsimp [f_reset]
          simp only [Equiv.symm_apply_apply]
          dsimp [resetTrans, toRes]
          have hnot_rec : ¬ IsRec f (f mid b) :=
            hfb.symm ▸ ((mem_transReachSet_iff f s₀ c).mp hc_tr).2
          simp only [hnot_rec, ↓reduceDIte]
          congr 2; exact Subtype.ext hfb
        rcases hstep with ht | hf
        · left; exact hstep_res true ht
        · right; exact hstep_res false hf

    have hreach_from_s0_to_abs : ∀ b_abs : Bool,
        Reach f_reset (eRes s₀_res) (eRes (Sum.inr b_abs)) := by
      intro b_abs
      obtain ⟨R_t, hRt_mem⟩ : (if b_abs then Jp else Jq).Nonempty := by
        cases b_abs with
        | false => exact hJq_ne
        | true => exact hJp_ne
      have hRt_rc : R_t ∈ recClasses f s₀ := by
        cases b_abs with
        | true => exact Finset.filter_subset _ _ hRt_mem
        | false => exact Finset.filter_subset _ _ hRt_mem
      obtain ⟨w₀, hw₀_mem, hRt_eq⟩ := Finset.mem_image.mp hRt_rc
      obtain ⟨hsw₀, hw₀_rec⟩ := (mem_reachRecSet_iff f s₀ w₀).mp hw₀_mem
      obtain ⟨x_tr, y_rec, hx_tr_p, hy_not_tr, hedge⟩ :=
        exists_pred_exit f (fun z => z ∈ Tr) hsw₀ hs₀_tr
          (fun h => ((mem_transReachSet_iff f s₀ w₀).mp h).2 hw₀_rec)
      -- Wait: ensure y_rec is actually in R_t? Careful: exists_pred_exit finds the FIRST exit
      -- along the specific path s₀ ⇝ w₀; once outside Tr, y_rec is recurrent, AND Reach f y_rec w₀!
      -- Wait: exists_pred_exit didn't record Reach f y_rec w₀! Let's prove exists_pred_exit_with_tail!
      have hex_tail : ∃ x y : Fin S, Reach f s₀ x ∧ x ∈ Tr ∧ y ∉ Tr ∧
          (f x true = y ∨ f x false = y) ∧ Reach f y w₀ := by
        clear x_tr y_rec hx_tr_p hy_not_tr hedge
        have hgen : ∀ z : Fin S, Reach f s₀ z → z ∉ Tr →
            ∃ x y : Fin S, Reach f s₀ x ∧ x ∈ Tr ∧ y ∉ Tr ∧
              (f x true = y ∨ f x false = y) ∧ Reach f y z := by
          intro z hsz
          induction hsz with
          | refl => intro hnot; exact absurd hs₀_tr hnot
          | @tail mid c h_smid hstep ih =>
            intro hc_not
            by_cases hmid_in : mid ∈ Tr
            · exact ⟨mid, c, h_smid, hmid_in, hc_not, hstep, Relation.ReflTransGen.refl⟩
            · obtain ⟨x, y, hsx, hx_in, hy_not, hxy, hy_mid⟩ := ih hmid_in
              exact ⟨x, y, hsx, hx_in, hy_not, hxy, Relation.ReflTransGen.tail hy_mid hstep⟩
        exact hgen w₀ hsw₀ (fun h => ((mem_transReachSet_iff f s₀ w₀).mp h).2 hw₀_rec)
      obtain ⟨x, y, hsx, hx_in, hy_not, hxy, hy_w0⟩ := hex_tail
      have hsy : Reach f s₀ y := Relation.ReflTransGen.tail hsx hxy
      have hy_rec : IsRec f y := by
        by_contra hnr
        exact hy_not ((mem_transReachSet_iff f s₀ y).mpr ⟨hsy, hnr⟩)
      have hy_class : recClass f y = R_t := by
        rw [← hRt_eq]
        exact ((isRec_of_reach hy_rec hy_w0).2).symm
      have h_s0_x := hreach_res_trans s₀ x Relation.ReflTransGen.refl hsx hx_in
      refine Relation.ReflTransGen.tail h_s0_x ?_
      have hstep_abs : ∀ b : Bool, f x b = y →
          f_reset (eRes (Sum.inl ⟨x, hx_in⟩)) b = eRes (Sum.inr b_abs) := by
        intro b hfb
        dsimp [f_reset]; simp only [Equiv.symm_apply_apply]
        dsimp [resetTrans, toRes]
        have hrec_fb : IsRec f (f x b) := hfb.symm ▸ hy_rec
        simp only [hrec_fb, ↓reduceDIte]
        congr 2
        have hcl_fb : recClass f (f x b) = R_t := hfb.symm ▸ hy_class
        rw [hcl_fb]
        cases b_abs with
        | true =>
          simp only [↓reduceIte] at hRt_mem
          simp [hRt_mem]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hRt_mem
          have hnot_p : R_t ∉ Jp := fun hp =>
            (Finset.mem_filter.mp hRt_mem).2 (Finset.mem_filter.mp hp).2
          simp [hnot_p]
      rcases hxy with ht | hf
      · left; exact hstep_abs true ht
      · right; exact hstep_abs false hf

    have hreach_to_s0 : ∀ x : ResetType, Reach f_reset (eRes x) (eRes s₀_res) := by
      intro x
      rcases x with ⟨u, hu⟩ | b_abs
      · obtain ⟨w, huw, hw_rec⟩ := exists_rec_reachable f u
        have hsu : Reach f s₀ u := ((mem_transReachSet_iff f s₀ u).mp hu).1
        -- First exit from Tr along u ⇝ w
        have hex : ∃ x₁ y₁ : Fin S, Reach f u x₁ ∧ x₁ ∈ Tr ∧ y₁ ∉ Tr ∧
            (f x₁ true = y₁ ∨ f x₁ false = y₁) := by
          have hgen : ∀ z : Fin S, Reach f u z → z ∉ Tr →
              ∃ x₁ y₁ : Fin S, Reach f u x₁ ∧ x₁ ∈ Tr ∧ y₁ ∉ Tr ∧
                (f x₁ true = y₁ ∨ f x₁ false = y₁) := by
            intro z huz
            induction huz with
            | refl => intro hn; exact absurd hu hn
            | @tail mid c h_umid hstep ih =>
              intro hc_not
              by_cases hmid_in : mid ∈ Tr
              · exact ⟨mid, c, h_umid, hmid_in, hc_not, hstep⟩
              · exact ih hmid_in
          exact hgen w huw (fun h => ((mem_transReachSet_iff f s₀ w).mp h).2 hw_rec)
        obtain ⟨x₁, y₁, hux₁, hx₁_in, hy₁_not, hstep₁⟩ := hex
        have h_u_x1 := hreach_res_trans u x₁ hsu hux₁ hx₁_in
        have hsx₁ : Reach f s₀ x₁ := hsu.trans hux₁
        have hsy₁ : Reach f s₀ y₁ := Relation.ReflTransGen.tail hsx₁ hstep₁
        have hy₁_rec : IsRec f y₁ := by
          by_contra hnr; exact hy₁_not ((mem_transReachSet_iff f s₀ y₁).mpr ⟨hsy₁, hnr⟩)
        set b_y := decide (recClass f y₁ ∈ Jp)
        have h_x1_abs : Reach f_reset (eRes (Sum.inl ⟨x₁, hx₁_in⟩)) (eRes (Sum.inr b_y)) := by
          refine Relation.ReflTransGen.single ?_
          have hs : ∀ b : Bool, f x₁ b = y₁ →
              f_reset (eRes (Sum.inl ⟨x₁, hx₁_in⟩)) b = eRes (Sum.inr b_y) := by
            intro b hfb
            dsimp [f_reset]; simp only [Equiv.symm_apply_apply]
            dsimp [resetTrans, toRes]
            have hr : IsRec f (f x₁ b) := hfb.symm ▸ hy₁_rec
            simp only [hr, ↓reduceDIte]
            congr 3; rw [hfb]
          rcases hstep₁ with ht | hf
          · left; exact hs true ht
          · right; exact hs false hf
        have h_abs_s0 : Reach f_reset (eRes (Sum.inr b_y)) (eRes s₀_res) := by
          refine Relation.ReflTransGen.single (Or.inl ?_)
          dsimp [f_reset]; simp [resetTrans]
        exact (h_u_x1.trans h_x1_abs).trans h_abs_s0
      · refine Relation.ReflTransGen.single (Or.inl ?_)
        dsimp [f_reset]; simp [resetTrans]

    have hirr_res : IsIrreducible f_reset := by
      intro i j
      have hi_s0 := hreach_to_s0 (eRes.symm i)
      simp only [Equiv.apply_symm_apply] at hi_s0
      have hs0_j : Reach f_reset (eRes s₀_res) (eRes (eRes.symm j)) := by
        rcases hy : eRes.symm j with ⟨v, hv⟩ | b_abs
        · have hsv : Reach f s₀ v := ((mem_transReachSet_iff f s₀ v).mp hv).1
          exact hreach_res_trans s₀ v Relation.ReflTransGen.refl hsv hv
        · exact hreach_from_s0_to_abs b_abs
      simp only [Equiv.apply_symm_apply] at hs0_j
      exact hi_s0.trans hs0_j

    -- 3. Verify anchor bounds and strict positivity of w_res p, w_res q
    have hinv_p := hinv_res p hp0 hp1 hsum_hit_p
    have hinv_q := hinv_res q hq0 hq1 hsum_hit_q
    set i_h := eRes s₀_res
    set i_q := eRes (Sum.inr false)
    set i_p := eRes (Sum.inr true)

    have hw_s0_ge1 : ∀ θ : ℝ, 0 < θ → θ < 1 → 1 ≤ w_res θ i_h := by
      intro θ hθ0 hθ1
      dsimp [w_res, i_h]; simp only [Equiv.symm_apply_apply]
      dsimp [wReset, s₀_res]
      have hs0_tr_all : s₀ ∈ transSet f :=
        (mem_transSet_iff f s₀).mpr ((mem_transReachSet_iff f s₀ s₀).mp hs₀_tr).2
      have h0_le := le_of_lt hθ0; have h1_le := le_of_lt hθ1
      have hmono : Monotone (fun K => ∑ t ∈ Finset.range K, distAt f θ s₀ t s₀) := fun a b hab =>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
          (fun t _ _ => distAt_nonneg f h0_le h1_le s₀ t s₀)
      have h1 : (1 : ℝ) = ∑ t ∈ Finset.range 1, distAt f θ s₀ t s₀ := by
        simp [distAt, initDist]
      rw [h1]
      exact ge_of_tendsto (greenMeasure_tendsto hS f hθ0 hθ1 s₀ hs0_tr_all)
        (Filter.eventually_atTop.mpr ⟨1, fun K hK => hmono hK⟩)

    have hw_nonneg : ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ i, 0 ≤ w_res θ i := by
      intro θ hθ0 hθ1 i
      have h0_le := le_of_lt hθ0; have h1_le := le_of_lt hθ1
      dsimp [w_res]
      rcases eRes.symm i with ⟨u, hu⟩ | b_abs
      · dsimp [wReset]
        have hu_tr_all : u ∈ transSet f :=
          (mem_transSet_iff f u).mpr ((mem_transReachSet_iff f s₀ u).mp hu).2
        exact ge_of_tendsto (greenMeasure_tendsto hS f hθ0 hθ1 s₀ hu_tr_all)
          (Filter.Eventually.of_forall (fun K =>
            Finset.sum_nonneg (fun t _ => distAt_nonneg f h0_le h1_le s₀ t u)))
      · cases b_abs
        · dsimp [wReset]
          exact Finset.sum_nonneg (fun R hR =>
            le_of_lt (hitProb_pos_of_mem_recClasses f hθ0 hθ1 s₀ (Finset.filter_subset _ _ hR)))
        · dsimp [wReset]
          exact Finset.sum_nonneg (fun R hR =>
            le_of_lt (hitProb_pos_of_mem_recClasses f hθ0 hθ1 s₀ (Finset.filter_subset _ _ hR)))

    have hw_pos : ∀ θ : ℝ, 0 < θ → θ < 1 →
        stepDist f_reset θ (w_res θ) = w_res θ → ∀ j, 0 < w_res θ j := by
      intro θ hθ0 hθ1 hinv j
      have h0 := lt_of_lt_of_le one_pos (hw_s0_ge1 θ hθ0 hθ1)
      have hm_pos : 0 < min θ (1 - θ) := lt_min hθ0 (by linarith)
      have hnn := hw_nonneg θ hθ0 hθ1
      have hr := hirr_res i_h j
      induction hr with
      | refl => exact h0
      | @tail mid c _ hstep ih =>
        exact lt_of_lt_of_le (mul_pos hm_pos ih)
          (edge_mass_lower hinv hnn (le_of_lt hθ0) (le_of_lt hθ1) hstep)

    have hwp_pos := hw_pos p hp0 hp1 hinv_p
    have hwq_pos := hw_pos q hq0 hq1 hinv_q
    have hh_p := hw_s0_ge1 p hp0 hp1
    have hh_q := hw_s0_ge1 q hq0 hq1

    have hiq_wq : w_res q i_q = ∑ R ∈ Jq, hitProb f q s₀ R := by
      dsimp [w_res, i_q]; simp [wReset]
    have hiq_wp : w_res p i_q = ∑ R ∈ Jq, hitProb f p s₀ R := by
      dsimp [w_res, i_q]; simp [wReset]
    have hip_wp : w_res p i_p = ∑ R ∈ Jp, hitProb f p s₀ R := by
      dsimp [w_res, i_p]; simp [wReset]
    have hip_wq : w_res q i_p = ∑ R ∈ Jp, hitProb f q s₀ R := by
      dsimp [w_res, i_p]; simp [wReset]

    have hsum_pq_p := hJp_Jq_union (hitProb f p s₀)
    rw [hsum_hit_p] at hsum_pq_p
    have hsum_pq_q := hJp_Jq_union (hitProb f q s₀)
    rw [hsum_hit_q] at hsum_pq_q

    have h1N_le_half : 1 / (N_abs : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)

    have hiq_q_ge : 1 / (N_abs : ℝ) ≤ w_res q i_q := by rw [hiq_wq]; linarith
    have hiq_q_le1 : w_res q i_q ≤ 1 := by rw [hiq_wq]; linarith
    have hiq_p_le : w_res p i_q ≤ 2 * P_hit := by rw [hiq_wp]; linarith
    have hip_p_ge : 1 / (N_abs : ℝ) ≤ w_res p i_p := by rw [hip_wp]; linarith
    have hip_p_le1 : w_res p i_p ≤ 1 := by rw [hip_wp]; linarith
    have hip_q_le : w_res q i_p ≤ 2 * P_hit := by rw [hip_wq]; linarith

    exact absorbing_reset_core_bound hq0 hqp hp1 hN_abs1 hN_abs1 le_rfl hirr_res
      hwp_pos hwq_pos hinv_p hinv_q
      hiq_q_ge hiq_q_le1 hiq_p_le hip_p_ge hip_p_le1 hip_q_le hh_p hh_q

/-! ### Master Theorem: Unconditional Non-Unichain Deterministic Converse -/

theorem universal_deterministic_converse_proof (p q : ℝ)
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (S : ℕ) (hS : 1 ≤ S)
    (f : DetMachine S) (s₀ : Fin S) (d : Fin S → Bool) :
    ∃ Pe : ℝ,
      Filter.Tendsto (cesaroError f p q s₀ d) Filter.atTop (nhds Pe) ∧
      (c_star p q / (S : ℝ) ^ 2) * Real.exp (-(E_rand p q - eta p q) * (S : ℝ)) ≤ Pe ∧
      -Real.log Pe / (S : ℝ) ≤
        E_rand p q - eta p q + (2 * Real.log (S : ℝ) - Real.log (c_star p q)) / (S : ℝ) := by
  have hp0 : 0 < p := lt_trans hq0 hqp
  have hq1 : q < 1 := lt_trans hqp hp1
  obtain ⟨μp, htp, hstat_p, htrp, hunrp, hrec_p⟩ :=
    exists_unique_cesaroDist_limit hS f hp0 hp1 s₀
  obtain ⟨μq, htq, hstat_q, htrq, hunrq, hrec_q⟩ :=
    exists_unique_cesaroDist_limit hS f hq0 hq1 s₀
  set Pe := (1 / 2 : ℝ) *
    ((∑ i : Fin S, if d i = false then μp i else 0) +
     (∑ i : Fin S, if d i = true then μq i else 0))

  -- 1. Tendsto cesaroError → Pe
  have htend_Pe : Filter.Tendsto (cesaroError f p q s₀ d) Filter.atTop (nhds Pe) := by
    have hrew : cesaroError f p q s₀ d = fun M =>
        (1 / 2 : ℝ) *
          ((∑ i : Fin S, if d i = false then cesaroDist f p s₀ M i else 0) +
           (∑ i : Fin S, if d i = true then cesaroDist f q s₀ M i else 0)) := by
      ext M; exact cesaroError_eq_cesaroDist f p q s₀ d M
    rw [hrew]
    refine tendsto_const_nhds.mul ((tendsto_sum_finset _ (fun i _ => ?_)).add
      (tendsto_sum_finset _ (fun i _ => ?_)))
    · split_ifs
      · exact htp i
      · exact tendsto_const_nhds
    · split_ifs
      · exact htq i
      · exact tendsto_const_nhds

  -- 2. Decompose Pe over reachable recurrent classes
  have hsum_hit_p : ∑ R ∈ recClasses f s₀, hitProb f p s₀ R = 1 := by
    have h1 := sum_over_recClasses f s₀ μp htrp hunrp
    rw [hstat_p.2.1] at h1
    rw [h1]
    refine Finset.sum_congr rfl (fun R hR => ?_)
    obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hR
    exact (hrec_p u₀ ((mem_reachRecSet_iff f s₀ u₀).mp hu₀).2).symm
  have hsum_hit_q : ∑ R ∈ recClasses f s₀, hitProb f q s₀ R = 1 := by
    have h1 := sum_over_recClasses f s₀ μq htrq hunrq
    rw [hstat_q.2.1] at h1
    rw [h1]
    refine Finset.sum_congr rfl (fun R hR => ?_)
    obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hR
    exact (hrec_q u₀ ((mem_reachRecSet_iff f s₀ u₀).mp hu₀).2).symm

  have hPe_decomp : Pe = ∑ R ∈ recClasses f s₀,
      (1 / 2 : ℝ) *
        ((∑ u ∈ R, if d u = false then μp u else 0) +
         (∑ u ∈ R, if d u = true then μq u else 0)) := by
    have hp_dec := sum_over_recClasses f s₀ (fun i => if d i = false then μp i else 0)
      (fun i hi => by split_ifs <;> [exact htrp i hi; rfl])
      (fun i hi => by split_ifs <;> [exact hunrp i hi; rfl])
    have hq_dec := sum_over_recClasses f s₀ (fun i => if d i = true then μq i else 0)
      (fun i hi => by split_ifs <;> [exact htrq i hi; rfl])
      (fun i hi => by split_ifs <;> [exact hunrq i hi; rfl])
    dsimp [Pe]
    rw [hp_dec, hq_dec, ← Finset.sum_add_distrib, Finset.mul_sum]

  set c := E_rand p q - eta p q
  have hc_pos : 0 < c := by
    have := eta_pos_and_lt_E_rand hq0 hqp hp1; linarith
  have hc0_pos := c0_const_pos p q
  have hcstar_pos := c_star_pos p q
  have hS_pos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 0 < S)
  have hS_ge1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS

  have hPe_ge : (c_star p q / (S : ℝ) ^ 2) * Real.exp (-c * (S : ℝ)) ≤ Pe := by
    have hrc_ne := recClasses_nonempty f s₀
    by_cases hcard1 : (recClasses f s₀).card ≤ 1
    · -- Unichain / single reachable recurrent class: J = 1
      have hcard_eq1 : (recClasses f s₀).card = 1 :=
        le_antisymm hcard1 (Finset.card_pos.mpr hrc_ne)
      obtain ⟨R₀, hR₀_eq⟩ := Finset.card_eq_one.mp hcard_eq1
      have hR₀_mem : R₀ ∈ recClasses f s₀ := by rw [hR₀_eq]; exact Finset.mem_singleton_self R₀
      have ha1 : hitProb f p s₀ R₀ = 1 := by rw [hR₀_eq, Finset.sum_singleton] at hsum_hit_p; exact hsum_hit_p
      have hb1 : hitProb f q s₀ R₀ = 1 := by rw [hR₀_eq, Finset.sum_singleton] at hsum_hit_q; exact hsum_hit_q
      have hper := per_class_error_lower hq0 hqp hp1 s₀ d hstat_p htrp hrec_p
        hstat_q htrq hrec_q hR₀_mem
      rw [ha1, hb1, min_self, one_mul] at hper
      rw [hPe_decomp, hR₀_eq, Finset.sum_singleton]
      have hR0_ne := ((recClasses_props f s₀).1 R₀ hR₀_mem).1
      have hR0_pos : (0 : ℝ) < (R₀.card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr hR0_ne)
      have hR0_le_S : (R₀.card : ℝ) ≤ (S : ℝ) := by
        have : R₀.card ≤ S := le_trans (Finset.card_le_univ R₀) (by simp)
        exact_mod_cast this
      have hR0_le_S2 : (R₀.card : ℝ) ≤ (S : ℝ) ^ 2 := by
        have : (S : ℝ) ≤ (S : ℝ) ^ 2 := by nlinarith
        linarith
      have hdiv_le : c_star p q / (S : ℝ) ^ 2 ≤ c0_const p q / (R₀.card : ℝ) := by
        calc c_star p q / (S : ℝ) ^ 2
            ≤ c0_const p q / (S : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
          _ ≤ c0_const p q / (R₀.card : ℝ) :=
              div_le_div_of_nonneg_left (le_of_lt hc0_pos) hR0_pos hR0_le_S2
      have hexp_le : Real.exp (-c * (S : ℝ)) ≤ Real.exp (-c * (R₀.card : ℝ)) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact le_trans (mul_le_mul hdiv_le hexp_le (le_of_lt (Real.exp_pos _)) (by positivity)) hper
    · -- Multi-recurrent / non-unichain case: J ≥ 2
      have hcard2 : 2 ≤ (recClasses f s₀).card := by omega
      -- Choose R_* ∈ recClasses f s₀ maximizing R.card (minimizing bound)
      obtain ⟨R_star, hRstar_mem, hRstar_max⟩ :=
        Finset.exists_max_image (recClasses f s₀) (fun R => R.card) hrc_ne
      have hPe_fact : (∑ R ∈ recClasses f s₀, min (hitProb f p s₀ R) (hitProb f q s₀ R)) *
          ((c0_const p q / (R_star.card : ℝ)) * Real.exp (-c * (R_star.card : ℝ))) ≤ Pe := by
        rw [hPe_decomp, Finset.sum_mul]
        refine Finset.sum_le_sum (fun R hR => ?_)
        have hper := per_class_error_lower hq0 hqp hp1 s₀ d hstat_p htrp hrec_p
          hstat_q htrq hrec_q hR
        have hR_ne := ((recClasses_props f s₀).1 R hR).1
        have hR_pos : (0 : ℝ) < (R.card : ℝ) := by exact_mod_cast (Finset.card_pos.mpr hR_ne)
        have hR_le : (R.card : ℝ) ≤ (R_star.card : ℝ) := by
          exact_mod_cast (hRstar_max R hR)
        have hdiv : c0_const p q / (R_star.card : ℝ) ≤ c0_const p q / (R.card : ℝ) :=
          div_le_div_of_nonneg_left (le_of_lt hc0_pos) hR_pos hR_le
        have hexp : Real.exp (-c * (R_star.card : ℝ)) ≤ Real.exp (-c * (R.card : ℝ)) :=
          Real.exp_le_exp.mpr (by nlinarith)
        have hmin_nn : 0 ≤ min (hitProb f p s₀ R) (hitProb f q s₀ R) :=
          le_min (le_of_lt (hitProb_pos_of_mem_recClasses f hp0 hp1 s₀ hR))
            (le_of_lt (hitProb_pos_of_mem_recClasses f hq0 hq1 s₀ hR))
        exact le_trans (mul_le_mul_of_nonneg_left
          (mul_le_mul hdiv hexp (le_of_lt (Real.exp_pos _)) (by positivity)) hmin_nn) hper

      have hhit := two_absorber_hit_bound hS hq0 hqp hp1 s₀ hcard2 hsum_hit_p hsum_hit_q
      set T := (transReachSet f s₀).card
      -- Budget: T + R_star.card ≤ S - 1 because there is at least one other recurrent class!
      have hex_other : ((recClasses f s₀).erase R_star).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hRstar_mem]
        omega
      obtain ⟨R_other, hRother_er⟩ := hex_other
      obtain ⟨hRother_ne_star, hRother_mem⟩ := Finset.mem_erase.mp hRother_er
      obtain ⟨hprops, hdisj_rc, _⟩ := recClasses_props f s₀
      have hRother_card1 : 1 ≤ R_other.card := Finset.card_pos.mpr (hprops R_other hRother_mem).1
      have hRstar_card1 : 1 ≤ R_star.card := Finset.card_pos.mpr (hprops R_star hRstar_mem).1
      have hdisj_12 : Disjoint (transReachSet f s₀) R_star := by
        rw [Finset.disjoint_left]
        intro x hx_tr hx_st
        have hr := ((mem_reachRecSet_iff f s₀ x).mp ((hprops R_star hRstar_mem).2.1 hx_st)).2
        exact ((mem_transReachSet_iff f s₀ x).mp hx_tr).2 hr
      have hdisj_13 : Disjoint (transReachSet f s₀) R_other := by
        rw [Finset.disjoint_left]
        intro x hx_tr hx_ot
        have hr := ((mem_reachRecSet_iff f s₀ x).mp ((hprops R_other hRother_mem).2.1 hx_ot)).2
        exact ((mem_transReachSet_iff f s₀ x).mp hx_tr).2 hr
      have hdisj_23 : Disjoint R_star R_other :=
        hdisj_rc R_star hRstar_mem R_other hRother_mem hRother_ne_star.symm
      have hcard_sum : T + R_star.card + R_other.card ≤ S := by
        have hdisj_u : Disjoint (transReachSet f s₀ ∪ R_star) R_other :=
          Finset.disjoint_union_left.mpr ⟨hdisj_13, hdisj_23⟩
        have hc := Finset.card_le_univ ((transReachSet f s₀ ∪ R_star) ∪ R_other)
        rw [Finset.card_union_of_disjoint hdisj_u, Finset.card_union_of_disjoint hdisj_12,
          Fintype.card_fin] at hc
        exact hc
      have hT2_le_S : ((T + 2 : ℕ) : ℝ) ≤ (S : ℝ) := by
        have hs₀_tr := s0_mem_transReach_of_two_classes hcard2
        have : 1 ≤ T := Finset.card_pos.mpr ⟨s₀, hs₀_tr⟩
        exact_mod_cast (by omega : T + 2 ≤ S)
      have hRs_le_S : (R_star.card : ℝ) ≤ (S : ℝ) := by
        exact_mod_cast (by omega : R_star.card ≤ S)
      have hbudget_cast : ((T + 2 : ℕ) : ℝ) + (R_star.card : ℝ) ≤ (S : ℝ) + 1 := by
        exact_mod_cast (by omega : (T + 2) + R_star.card ≤ S + 1)

      have h2hit : 2 * ((c0_const p q / ((T + 2 : ℕ) : ℝ)) *
          Real.exp (-c * ((T + 2 : ℕ) : ℝ))) ≤
          ∑ R ∈ recClasses f s₀, min (hitProb f p s₀ R) (hitProb f q s₀ R) := by linarith
      have hprod_le_Pe : (2 * ((c0_const p q / ((T + 2 : ℕ) : ℝ)) *
            Real.exp (-c * ((T + 2 : ℕ) : ℝ)))) *
          ((c0_const p q / (R_star.card : ℝ)) * Real.exp (-c * (R_star.card : ℝ))) ≤ Pe :=
        le_trans (mul_le_mul_of_nonneg_right h2hit (by positivity)) hPe_fact

      have hT2_pos : (0 : ℝ) < ((T + 2 : ℕ) : ℝ) := by positivity
      have hRs_pos : (0 : ℝ) < (R_star.card : ℝ) := by exact_mod_cast hRstar_card1
      have hdenom_le : ((T + 2 : ℕ) : ℝ) * (R_star.card : ℝ) ≤ (S : ℝ) ^ 2 := by nlinarith
      have hprod_rew : (2 * ((c0_const p q / ((T + 2 : ℕ) : ℝ)) *
            Real.exp (-c * ((T + 2 : ℕ) : ℝ)))) *
          ((c0_const p q / (R_star.card : ℝ)) * Real.exp (-c * (R_star.card : ℝ))) =
          ((2 * c0_const p q ^ 2) / (((T + 2 : ℕ) : ℝ) * (R_star.card : ℝ))) *
          Real.exp (-c * (((T + 2 : ℕ) : ℝ) + (R_star.card : ℝ))) := by
        have hexp_add : Real.exp (-c * ((T + 2 : ℕ) : ℝ)) * Real.exp (-c * (R_star.card : ℝ)) =
            Real.exp (-c * (((T + 2 : ℕ) : ℝ) + (R_star.card : ℝ))) := by
          rw [← Real.exp_add]; ring_nf
        calc _ = ((2 * c0_const p q ^ 2) / (((T + 2 : ℕ) : ℝ) * (R_star.card : ℝ))) *
              (Real.exp (-c * ((T + 2 : ℕ) : ℝ)) * Real.exp (-c * (R_star.card : ℝ))) := by ring
          _ = _ := by rw [hexp_add]
      rw [hprod_rew] at hprod_le_Pe
      have hexp_budget : Real.exp (-c) * Real.exp (-c * (S : ℝ)) ≤
          Real.exp (-c * (((T + 2 : ℕ) : ℝ) + (R_star.card : ℝ))) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hdiv_S2 : (2 * c0_const p q ^ 2) / (S : ℝ) ^ 2 ≤
          (2 * c0_const p q ^ 2) / (((T + 2 : ℕ) : ℝ) * (R_star.card : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hT2_pos hRs_pos) hdenom_le
      have hcstar_le : c_star p q ≤ 2 * c0_const p q ^ 2 * Real.exp (-c) := min_le_right _ _
      calc (c_star p q / (S : ℝ) ^ 2) * Real.exp (-c * (S : ℝ))
          ≤ ((2 * c0_const p q ^ 2 * Real.exp (-c)) / (S : ℝ) ^ 2) * Real.exp (-c * (S : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hcstar_le (sq_nonneg _))
              (le_of_lt (Real.exp_pos _))
        _ = ((2 * c0_const p q ^ 2) / (S : ℝ) ^ 2) *
              (Real.exp (-c) * Real.exp (-c * (S : ℝ))) := by ring
        _ ≤ ((2 * c0_const p q ^ 2) / (((T + 2 : ℕ) : ℝ) * (R_star.card : ℝ))) *
              Real.exp (-c * (((T + 2 : ℕ) : ℝ) + (R_star.card : ℝ))) :=
            mul_le_mul hdiv_S2 hexp_budget (by positivity) (by positivity)
        _ ≤ Pe := hprod_le_Pe

  -- 3. Deduce explicit finite-S exponent inequality
  have hlow_pos : 0 < (c_star p q / (S : ℝ) ^ 2) * Real.exp (-c * (S : ℝ)) := by positivity
  have hlog_Pe := Real.log_le_log hlow_pos hPe_ge
  rw [Real.log_mul (ne_of_gt (div_pos hcstar_pos (sq_pos_of_pos hS_pos)))
      (ne_of_gt (Real.exp_pos _)),
    Real.log_div (ne_of_gt hcstar_pos) (ne_of_gt (sq_pos_of_pos hS_pos)),
    Real.log_pow, Real.log_exp] at hlog_Pe
  have hexp_bound : -Real.log Pe / (S : ℝ) ≤
      c + (2 * Real.log (S : ℝ) - Real.log (c_star p q)) / (S : ℝ) := by
    rw [div_le_iff₀ hS_pos]
    have hrew : (c + (2 * Real.log (S : ℝ) - Real.log (c_star p q)) / (S : ℝ)) * (S : ℝ) =
        c * (S : ℝ) + 2 * Real.log (S : ℝ) - Real.log (c_star p q) := by
      field_simp [ne_of_gt hS_pos]; ring
    rw [hrew]
    push_cast at hlog_Pe
    linarith
  exact ⟨Pe, htend_Pe, hPe_ge, hexp_bound⟩

end HellmanCoverConverse
