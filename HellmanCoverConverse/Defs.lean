module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Definitions for Deterministic Finite-Memory Hypothesis Testing

Core model definitions and explicit closed-form constants for the universal
deterministic converse to the Hellman–Cover (1970) and
Berg–Ordentlich–Shayevitz (2020) finite-memory binary hypothesis testing problem.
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

end HellmanCoverConverse
