module

public import HellmanCoverConverse

@[expose] public section

/-!
# Proved Solution Surface

Connects every declaration advertised in `Challenge.lean` to its complete
machine-checked proof in `HellmanCoverConverse`, using only the standard axioms
`propext`, `Quot.sound`, and `Classical.choice`.
-/

namespace HellmanCoverConverse

theorem eta_pos_and_lt_randomized (p q : ℝ)
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    0 < eta p q ∧ eta p q < E_rand p q ∧ 0 < c0_const p q ∧ 0 < c_star p q := by
  obtain ⟨h1, h2⟩ := eta_pos_and_lt_E_rand hq0 hqp hp1
  exact ⟨h1, h2, c0_const_pos p q, c_star_pos p q⟩

theorem bos_golden_ratio_blind_zone (q : ℝ)
    (hq_low : (3 - Real.sqrt 5) / 2 ≤ q) (hq_high : q < 1 / 2) :
    E_rand (1 - q) q ≤ d_BOS (1 - q) q ∧
      E_rand (1 - q) q - eta (1 - q) q < E_rand (1 - q) q :=
  bos_golden_ratio_blind_zone_proof q hq_low hq_high

theorem bos_onesided_blind_zone (p q : ℝ)
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hside : 1 / 2 ≤ q ∨ p ≤ 1 / 2) :
    (1 / 2 : ℝ) * Real.log 2 ≤ d_BOS p q :=
  bos_onesided_floor_proof p q hq0 hqp hp1 hside

theorem irreducible_stationary_converse (p q : ℝ)
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (S : ℕ) (hS : 1 ≤ S) (f : DetMachine S) (hirr : IsIrreducible f)
    (μp μq : Fin S → ℝ)
    (hstat_p : IsStationary f p μp) (hstat_q : IsStationary f q μq) :
    (c0_const p q / (S : ℝ)) *
      Real.exp (-(E_rand p q - eta p q) * (S : ℝ)) ≤ optStatError μp μq :=
  irreducible_stationary_core_bound hq0 hqp hp1 hS hirr hstat_p hstat_q

theorem universal_deterministic_converse (p q : ℝ)
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (S : ℕ) (hS : 1 ≤ S)
    (f : DetMachine S) (s₀ : Fin S) (d : Fin S → Bool) :
    ∃ Pe : ℝ,
      Filter.Tendsto (cesaroError f p q s₀ d) Filter.atTop (nhds Pe) ∧
      (c_star p q / (S : ℝ) ^ 2) *
        Real.exp (-(E_rand p q - eta p q) * (S : ℝ)) ≤ Pe ∧
      -Real.log Pe / (S : ℝ) ≤
        E_rand p q - eta p q +
          (2 * Real.log (S : ℝ) - Real.log (c_star p q)) / (S : ℝ) :=
  universal_deterministic_converse_proof p q hq0 hqp hp1 S hS f s₀ d

end HellmanCoverConverse
