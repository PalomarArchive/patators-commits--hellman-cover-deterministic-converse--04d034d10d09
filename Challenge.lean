module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
# Universal Converse for Deterministic Finite-Memory Binary Hypothesis Testing

Human-auditable statement surface for the unconditional finite-size and asymptotic
converse to the Hellman–Cover (1970) and Berg–Ordentlich–Shayevitz (2020)
deterministic finite-memory binary hypothesis testing problem.

## Mathematical Setting

An `S`-state deterministic finite-memory machine `(f, s₀, d)` observes an i.i.d.
binary stream `Z₁, Z₂, …` distributed as either `H₁ : Bern(p)` (`true` with
probability `p`) or `H₀ : Bern(q)` (`true` with probability `q`), where
`0 < q < p < 1`, under uniform prior `(1/2, 1/2)`:
- `f : Fin S → Bool → Fin S` is a deterministic state-transition function;
- `s₀ : Fin S` is the initial state at `t = 0`;
- `d : Fin S → Bool` is a deterministic decision rule (`true` for `H₁`, `false` for `H₀`);
- `cesaroError f p q s₀ d M` is the exact time-averaged Bayes error probability
  over the first `M` steps (Hellman & Cover, *Ann. Math. Stat.* 1970, Eq. (2);
  Berg, Ordentlich & Shayevitz, *IEEE ISIT* 2020, Section II).

For randomized `S`-state machines, Hellman and Cover (1970) proved that the optimal
error exponent per state is `E_rand(p, q) = (1/2) ln ((p(1 - q)) / (q(1 - p)))`.
For deterministic `S`-state machines, Berg, Ordentlich, and Shayevitz (ISIT 2020)
established the upper bound `d_BOS(p, q)`, which degenerates at or above
`E_rand(p, q)` throughout:
1. the symmetric golden-ratio regime `p = 1 - q`, `q ∈ [(3 - √5)/2, 1/2)`, and
2. a neighborhood of the diagonal `p = q` across both one-sided regimes
   `1/2 ≤ q < p < 1` and `0 < q < p ≤ 1/2` (where `d_BOS(p, q) ≥ (1/2) ln 2`).

## Principal Results Advertised Here

Without any `unichain`, `irreducible`, or `aperiodic` assumption on `f`, we define
explicit closed-form elementary functions `eta(p, q) > 0` and `c_star(p, q) > 0`
for all `0 < q < p < 1` and prove:
1. `eta_pos_and_lt_randomized`: `0 < eta(p, q) < E_rand(p, q)` and `c_star(p, q) > 0`;
2. `bos_golden_ratio_blind_zone` and `bos_onesided_blind_zone`: `d_BOS` fails to
   separate deterministic from randomized memory in both blind zones, whereas
   `E_rand(p, q) - eta(p, q) < E_rand(p, q)` holds everywhere;
3. `irreducible_stationary_converse`: for every irreducible deterministic `S`-state
   machine (even under an optimal randomized decision rule `optStatError`),
   `optStatError μp μq ≥ (c0_const(p, q) / S) * exp (-(E_rand(p, q) - eta(p, q)) * S)`;
4. `universal_deterministic_converse`: for **every** `S ≥ 1` and **every**
   deterministic machine `(f, s₀, d)` (including reducible, absorbing, periodic,
   and multi-recurrent chains), `cesaroError f p q s₀ d M` converges as `M → ∞`
   to an exact limit `Pe` satisfying
   `Pe ≥ (c_star(p, q) / S²) * exp (-(E_rand(p, q) - eta(p, q)) * S)` and
   `-ln(Pe) / S ≤ E_rand(p, q) - eta(p, q) + (2 ln S - ln c_star(p, q)) / S`.
-/

namespace HellmanCoverConverse

/-- A deterministic `S`-state finite-memory transition rule updating the current
state in `Fin S` upon observing a binary sample (`true` = `1`, `false` = `0`). -/
abbrev DetMachine (S : ℕ) : Type := Fin S → Bool → Fin S

/-- Initial point-mass probability distribution concentrated at state `s₀`. -/
noncomputable def initDist {S : ℕ} (s₀ : Fin S) : Fin S → ℝ :=
  fun i => if i = s₀ then 1 else 0

/-- One-step Markov state-distribution evolution under i.i.d. `Bernoulli(θ)`
observations (`true` with probability `θ`, `false` with probability `1 - θ`). -/
noncomputable def stepDist {S : ℕ} (f : DetMachine S) (θ : ℝ) (μ : Fin S → ℝ) : Fin S → ℝ :=
  fun j => ∑ i : Fin S, μ i *
    ((if f i true = j then θ else 0) + (if f i false = j then 1 - θ else 0))

/-- Instantaneous Bayes error probability at time step `t` under uniform prior `(1/2, 1/2)`
when testing `H₁ : Bern(p)` (`d i = true`) against `H₀ : Bern(q)` (`d i = false`). -/
noncomputable def stepError {S : ℕ} (f : DetMachine S) (p q : ℝ)
    (s₀ : Fin S) (d : Fin S → Bool) (t : ℕ) : ℝ :=
  (1 / 2 : ℝ) *
    ((∑ i : Fin S, if d i = false then (stepDist f p)^[t] (initDist s₀) i else 0) +
     (∑ i : Fin S, if d i = true then (stepDist f q)^[t] (initDist s₀) i else 0))

/-- Cesàro time-averaged Bayes error probability over the first `M` steps
(Hellman–Cover 1970, Eq. (2); Berg–Ordentlich–Shayevitz 2020, Section II). -/
noncomputable def cesaroError {S : ℕ} (f : DetMachine S) (p q : ℝ)
    (s₀ : Fin S) (d : Fin S → Bool) (M : ℕ) : ℝ :=
  (1 / (M : ℝ)) * ∑ t ∈ Finset.range M, stepError f p q s₀ d t

/-- Stationary probability distribution predicate for `(f, θ)`. -/
def IsStationary {S : ℕ} (f : DetMachine S) (θ : ℝ) (μ : Fin S → ℝ) : Prop :=
  (∀ i : Fin S, 0 ≤ μ i) ∧ (∑ i : Fin S, μ i = 1) ∧ stepDist f θ μ = μ

/-- Optimal stationary Bayes error probability `(1/2) ∑ᵢ min(μᵢᵖ, μᵢᵍ)` under uniform prior. -/
noncomputable def optStatError {S : ℕ} (μp μq : Fin S → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin S, min (μp i) (μq i)

/-- Directed state reachability in the transition graph of `f`. -/
def Reach {S : ℕ} (f : DetMachine S) : Fin S → Fin S → Prop :=
  Relation.ReflTransGen (fun u v => f u true = v ∨ f u false = v)

/-- Strong connectivity (irreducibility) of the deterministic transition graph `f`. -/
def IsIrreducible {S : ℕ} (f : DetMachine S) : Prop :=
  ∀ u v : Fin S, Reach f u v

/-- Classical Hellman–Cover (1970) randomized finite-memory error exponent
`E_rand(p, q) = (1/2) ln ((p(1 - q)) / (q(1 - p)))`. -/
noncomputable def E_rand (p q : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((p * (1 - q)) / (q * (1 - p)))

/-- Berg–Ordentlich–Shayevitz (ISIT 2020, Theorem 1) deterministic upper bound
`d_BOS(p, q) = - (ln min(p, 1-p) * ln min(q, 1-q)) / (ln min(p, 1-p) + ln min(q, 1-q))`. -/
noncomputable def d_BOS (p q : ℝ) : ℝ :=
  -(Real.log (min p (1 - p)) * Real.log (min q (1 - q))) /
    (Real.log (min p (1 - p)) + Real.log (min q (1 - q)))

/-- Minimum single-step transition probability `m(p, q) = min(p, 1-p, q, 1-q)`. -/
noncomputable def minParam (p q : ℝ) : ℝ :=
  min (min p (1 - p)) (min q (1 - q))

/-- Explicit cut-concentration tolerance `ε₀(p, q)`. -/
noncomputable def eps0 (p q : ℝ) : ℝ :=
  min (1 / 5 : ℝ) (min (minParam p q / 2) ((2 * E_rand p q) / 32))

/-- Explicit good-cut loss threshold `τ(p, q) > 0`. -/
noncomputable def tau (p q : ℝ) : ℝ :=
  min (1 / 2 : ℝ)
    (min ((2 * E_rand p q) / 16)
      (((1 - Real.exp (-(3 / 2 : ℝ) * E_rand p q)) / 2) * eps0 p q))

/-- Explicit universal strict exponent gap `η(p, q) > 0` separating deterministic
from randomized finite-memory hypothesis testing across all `0 < q < p < 1`. -/
noncomputable def eta (p q : ℝ) : ℝ :=
  (2 * E_rand p q) /
    (8 * (1 + 4 * (-Real.log (minParam p q)) * (3 / tau p q + 1 / (2 * E_rand p q))))

/-- Explicit additive log-prefactor constant `K(p, q)`. -/
noncomputable def K_const (p q : ℝ) : ℝ :=
  (3 * (2 * E_rand p q) + 16 * (-Real.log (minParam p q))) /
    (2 * (1 + 4 * (-Real.log (minParam p q)) * (3 / tau p q + 1 / (2 * E_rand p q))))

/-- Explicit irreducible and two-absorber prefactor `c₀(p, q) = e^{-K(p, q)} / 2`. -/
noncomputable def c0_const (p q : ℝ) : ℝ :=
  Real.exp (-K_const p q) / 2

/-- Explicit universal general-machine prefactor `c_*(p, q) > 0`. -/
noncomputable def c_star (p q : ℝ) : ℝ :=
  min (c0_const p q) (2 * c0_const p q ^ 2 * Real.exp (-(E_rand p q - eta p q)))

/-- The explicit exponent gap `η(p, q)` and prefactors `c₀(p, q)`, `c_*(p, q)` are
strictly positive throughout the open triangle `0 < q < p < 1`, with `η(p, q) < E_rand(p, q)`. -/
theorem eta_pos_and_lt_randomized (p q : ℝ)
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1) :
    0 < eta p q ∧ eta p q < E_rand p q ∧ 0 < c0_const p q ∧ 0 < c_star p q := by
  sorry

/-- Throughout the symmetric golden-ratio regime `q ∈ [(3 - √5)/2, 1/2)` with `p = 1 - q`,
the Berg–Ordentlich–Shayevitz (ISIT 2020) bound `d_BOS(1 - q, q)` lies at or above
`E_rand(1 - q, q)`, whereas `E_rand(1 - q, q) - η(1 - q, q)` is strictly below `E_rand(1 - q, q)`. -/
theorem bos_golden_ratio_blind_zone (q : ℝ)
    (hq_low : (3 - Real.sqrt 5) / 2 ≤ q) (hq_high : q < 1 / 2) :
    E_rand (1 - q) q ≤ d_BOS (1 - q) q ∧
      E_rand (1 - q) q - eta (1 - q) q < E_rand (1 - q) q := by
  sorry

/-- Throughout both one-sided regimes (`1/2 ≤ q < p < 1` and `0 < q < p ≤ 1/2`),
`d_BOS(p, q)` is uniformly bounded below by `(1/2) ln 2` (failing to beat `E_rand(p, q)`
whenever `E_rand(p, q) ≤ (1/2) ln 2`). -/
theorem bos_onesided_blind_zone (p q : ℝ)
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (hside : 1 / 2 ≤ q ∨ p ≤ 1 / 2) :
    (1 / 2 : ℝ) * Real.log 2 ≤ d_BOS p q := by
  sorry

/-- Standalone stationary converse for every strongly connected (irreducible) deterministic
`S`-state machine, valid even under an optimal randomized state-decision rule `optStatError`. -/
theorem irreducible_stationary_converse (p q : ℝ)
    (hq0 : 0 < q) (hqp : q < p) (hp1 : p < 1)
    (S : ℕ) (hS : 1 ≤ S) (f : DetMachine S) (hirr : IsIrreducible f)
    (μp μq : Fin S → ℝ)
    (hstat_p : IsStationary f p μp) (hstat_q : IsStationary f q μq) :
    (c0_const p q / (S : ℝ)) *
      Real.exp (-(E_rand p q - eta p q) * (S : ℝ)) ≤ optStatError μp μq := by
  sorry

/-- Unconditional finite-size and exponent converse for **every** deterministic `S`-state
machine `(f, s₀, d)` across all `0 < q < p < 1` (with no `unichain`, `irreducible`, or
`aperiodic` restriction): the Cesàro Bayes error converges to an exact limit `Pe` satisfying
`Pe ≥ (c_*(p, q) / S²) * exp (-(E_rand(p, q) - η(p, q)) * S)` and the strict exponent gap
`-ln(Pe) / S ≤ E_rand(p, q) - η(p, q) + (2 ln S - ln c_*(p, q)) / S`. -/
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
          (2 * Real.log (S : ℝ) - Real.log (c_star p q)) / (S : ℝ) := by
  sorry

end HellmanCoverConverse
