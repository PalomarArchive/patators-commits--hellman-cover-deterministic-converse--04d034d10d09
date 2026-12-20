# Unconditional Converse for Deterministic Finite-Memory Binary Hypothesis Testing

Machine-checked **Lean 4.37.1 + Mathlib v4.37.1** formalization resolving the general converse for deterministic finite-memory binary hypothesis testing across the entire open parameter triangle $0 < q < p < 1$ — without any `unichain`, `irreducible`, or `aperiodic` restriction on the deterministic $S$-state transition graph.

Prepared for registration in the [Palomar](https://palomar-registry.org/) formalization registry via [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` unresolved `sorry`s in proof modules)
- **License:** Apache-2.0

---

## Mathematical Background & Principal Results

In their classical 1970 paper *Learning with Finite Memory* (*Ann. Math. Stat.* 41(3):765–782), **Martin E. Hellman** and **Thomas M. Cover** proved that an $S$-state **randomized** finite-memory machine testing $H_1 : \mathrm{Bern}(p)$ against $H_0 : \mathrm{Bern}(q)$ ($0 < q < p < 1$) under uniform prior $(1/2, 1/2)$ and Cesàro time-averaged Bayes error achieves optimal error decay scaling as $\exp(-E_{\mathrm{rand}}(p, q)\, S)$, where

$$E_{\mathrm{rand}}(p, q) = \frac{1}{2} \ln \frac{p(1-q)}{q(1-p)},$$

and posed the question of the optimal error probability achievable by **deterministic** (zero-randomization) time-invariant $S$-state machines $(f, s_0, d)$.

Fifty years later, **Tomer Berg, Or Ordentlich, and Ofer Shayevitz** (*IEEE ISIT* 2020, `arXiv:2005.07445`; surveyed in *IEEE JSAIT* 2024) established the upper bound

$$d_{\mathrm{BOS}}(p, q) = -\frac{\ln \min(p, 1-p)\,\ln \min(q, 1-q)}{\ln \min(p, 1-p) + \ln \min(q, 1-q)}.$$

However, $d_{\mathrm{BOS}}(p, q)$ degenerates at or above $E_{\mathrm{rand}}(p, q)$ in two broad regimes:
1. **Symmetric golden-ratio blind zone:** $p = 1 - q$ for all $q \in \bigl[\frac{3 - \sqrt{5}}{2}, \frac{1}{2}\bigr)$, where $d_{\mathrm{BOS}}(1-q, q) \ge E_{\mathrm{rand}}(1-q, q)$;
2. **One-sided low-SNR blind zones:** throughout $\frac{1}{2} \le q < p < 1$ and $0 < q < p \le \frac{1}{2}$, where $d_{\mathrm{BOS}}(p, q) \ge \frac{1}{2}\ln 2$ remains bounded away from zero even as $p \to q$ ($E_{\mathrm{rand}}(p, q) \to 0$).

### Advertised Theorems (`Challenge.lean` / `Solution.lean`)

All definitions in `Challenge.lean` (~200 lines, importing only `Mathlib.Analysis.SpecialFunctions.Log.Basic` and `Mathlib.Analysis.SpecialFunctions.Sqrt`) represent the exact finite-memory model directly, with explicit elementary closed-form constants $\eta(p, q) > 0$, $c_0(p, q) > 0$, and $c_*(p, q) > 0$:

1. **`HellmanCoverConverse.eta_pos_and_lt_randomized`**:
   For all $0 < q < p < 1$, $0 < \eta(p, q) < E_{\mathrm{rand}}(p, q)$, $c_0(p, q) > 0$, and $c_*(p, q) > 0$.
2. **`HellmanCoverConverse.bos_golden_ratio_blind_zone`**:
   For all $q \in \bigl[\frac{3 - \sqrt{5}}{2}, \frac{1}{2}\bigr)$, $E_{\mathrm{rand}}(1-q, q) \le d_{\mathrm{BOS}}(1-q, q)$, whereas $E_{\mathrm{rand}}(1-q, q) - \eta(1-q, q) < E_{\mathrm{rand}}(1-q, q)$.
3. **`HellmanCoverConverse.bos_onesided_blind_zone`**:
   Whenever $\frac{1}{2} \le q$ or $p \le \frac{1}{2}$ (with $0 < q < p < 1$), $\frac{1}{2}\ln 2 \le d_{\mathrm{BOS}}(p, q)$.
4. **`HellmanCoverConverse.irreducible_stationary_converse`**:
   For every strongly connected (irreducible) deterministic $S$-state machine $f$ and stationary distributions $\mu^p, \mu^q$ (even under an optimal randomized state-decision rule $\mathrm{optStatError}(\mu^p, \mu^q) = \frac{1}{2}\sum_i \min(\mu_i^p, \mu_i^q)$),
   $$\mathrm{optStatError}(\mu^p, \mu^q) \;\ge\; \frac{c_0(p, q)}{S} \exp\!\bigl(-(E_{\mathrm{rand}}(p, q) - \eta(p, q))\, S\bigr).$$
5. **`HellmanCoverConverse.universal_deterministic_converse`**:
   For **every** $S \ge 1$ and **every** deterministic $S$-state machine $(f, s_0, d)$ across all $0 < q < p < 1$ (including reducible, absorbing, periodic, and multi-recurrent transition graphs), the Cesàro Bayes error $\mathrm{cesaroError}(f, p, q, s_0, d, M)$ converges as $M \to \infty$ to an exact limit $P_e$ satisfying
   $$P_e \;\ge\; \frac{c_*(p, q)}{S^2} \exp\!\bigl(-(E_{\mathrm{rand}}(p, q) - \eta(p, q))\, S\bigr)$$
   and equivalently
   $$-\frac{\ln P_e}{S} \;\le\; E_{\mathrm{rand}}(p, q) - \eta(p, q) + \frac{2\ln S - \ln c_*(p, q)}{S}.$$

---

## Proof Architecture & Repository Map

- `Challenge.lean` — small, self-contained statement surface audited by human readers (imports only elementary real `log` and `sqrt` from Mathlib).
- `Solution.lean` — connects all five advertised theorem declarations in `comparator.json` to their complete proofs.
- `HellmanCoverConverse/Defs.lean` — shared definitions of the deterministic finite-memory Markov model and closed-form constants.
- `HellmanCoverConverse/Constants.lean` — positivity, bit-flip symmetry $(p, q) \mapsto (1-q, 1-p)$, exponential concentration inequalities, and the two BOS blind-zone proofs.
- `HellmanCoverConverse/CutLoss.lean` — likelihood-ratio state sorting, exact level-set cut-flux balance $F_k^\uparrow = F_k^\downarrow$, two-part flux sandwich $D\lambda_{k+1} \le F_k \le R\lambda_k$, canonical cut loss $\ell_k = g - \ln(\lambda_{k+1}/\lambda_k) \in [0, g]$ telescoping identity, regular-cut concentration, and fiber block-rank / no-bypass bound (`outdeg = 2`).
- `HellmanCoverConverse/CoreBound.lean` — three-zone transport dichotomy: balanced log-potential $\Psi_i = \rho\ln w_i^p + (1-\rho)\ln w_i^q$ with exact linear drift cancellation in the straddling zone $0 < q < \frac{1}{2} < p < 1$, first-crossing marked-block transport in the one-sided zone $\frac{1}{2} \le q < p < 1$ (plus bit-flip duality for $0 < q < p \le \frac{1}{2}$), yielding both the irreducible stationary bound and the $(T+2)$-state absorbing Green-reset bound.
- `HellmanCoverConverse/MarkovChain.lean` — finite deterministic Markov chain decomposition into closed recurrent classes and transient states, exact length-$S$ transient escape bound, geometric transient decay, finite Green potential $G_\theta(s_0, u)$, hitting probabilities, 6-line maximum-ratio uniqueness on strongly connected components, and Bolzano–Weierstrass Cesàro convergence for arbitrary periodic/multi-recurrent machines.
- `HellmanCoverConverse/GeneralConverse.lean` — general non-unichain reduction: exact Green-reset invariance on $\mathrm{Tr} \oplus \mathrm{Bool}$ ($(T+2)$ states) via finite-horizon telescoping when two or more recurrent classes are reachable, hitting-versus-decision error factorization $P_e \ge 2 P_{\mathrm{hit}} \min_R P_R$, and disjoint state-budget inequality $(T+2) + |R_*| \le S + 1$.
- `comparator.json` — `lake comparator` verification contract for all five theorems under `["propext", "Quot.sound", "Classical.choice"]`.
- `formalization.yaml` — Palomar `v0.4` formalization metadata.
- `docbuild/` — nested `doc-gen4` API documentation project.

---

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

The Linux CI workflow (`.github/workflows/ci.yml`) runs `check-lean-sources.py`, `validate-formalization.rb`, `lake build`, `doc-gen4`, and sandboxed `lake comparator` (including the bundled `nanoda_bin` and `con-ron` independent proof kernels). Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
