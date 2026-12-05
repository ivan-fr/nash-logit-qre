# Exceeding Universal Nash Equilibrium Bounds with Logit Quantal Response Equilibria

[![CI](https://github.com/ivan-fr/nash-logit-qre/actions/workflows/ci.yml/badge.svg)](https://github.com/ivan-fr/nash-logit-qre/actions/workflows/ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24872320.svg)](https://doi.org/10.5281/zenodo.24872320)

**Author:** Ivan Besevic (ESIEE-IT, Pontoise, France — ORCID `0009-0004-4124-1465`)

This repository contains the manuscript, standalone 250-digit outward-rounded interval verifier, and **complete pure-kernel Lean 4.36.0 formalization** (8 library modules, zero `sorry`, zero `admit`, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) establishing an **exact sharp threshold** at $2 \times 2$ ($\mu_{\mathrm{QRE}}(2, 2) = 3 = \mu_{\mathrm{Nash}}(2, 2)$) and **universal lower bounds** strictly exceeding the classical Nash ceiling $\mu_{\mathrm{Nash}}$ immediately beyond $2 \times 2$—across all $2 \times m$ ($m \ge 3$), all square $n \times n$ ($n \ge 3$, exponentially beating McMullen's universal Nash ceiling via $\Theta(3^n)$), explicit $2 \times 2 \times 2$ ($13 > 9$), and general larger rectangular games via block-product composition. Determining exact values of $\mu_{\mathrm{QRE}}$ beyond $2 \times 2$ (including the conjecture $\mu_{\mathrm{QRE}}(2, 3) = 5$) and even whether $\mu_{\mathrm{QRE}}(m, n)$ is finite for $(m, n) \ne (2, 2)$ remain open.

---

## Main Results

1. **Exact Sharp Threshold at $2 \times 2$ (`LogitQRE/QRE2x2.lean`):**
   $$\mu_{\mathrm{QRE}}(2, 2) = 3 = \mu_{\mathrm{Nash}}(2, 2)$$
   for arbitrary real payoffs and even heterogeneous precisions $\lambda_1, \lambda_2 \ge 0$, via a short log-concavity proof (`qre_2x2_at_most_three`). Sharpness is attained even by a strictly dominance-solvable $2 \times 2$ game (`#Nash = 1`, `witness_2x2_dom_solvable_exact_3qre`), whose two non-principal QREs form a disconnected closed isola.

2. **Immediate Universal Separation for $2 \times m$, $m \ge 3$ (`LogitQRE/Staircase2xm.lean`):**
   For every $m \ge 2$, an explicit polynomial-size strictly dominance-solvable $2 \times m$ staircase has a **unique** strict Nash equilibrium (`staircase_2xm_unique_nash`) yet at least **$2m - 1$** distinct, **strictly regular** (`IsRegularLogitQRE`, $\det J \ne 0$) Logit QREs (`staircase_2xm_dominance_solvable_ge_2m_minus_1`)—so persistence to generic perturbations follows directly by the Implicit Function Theorem—strictly exceeding the exact Nash ceiling $\mu_{\mathrm{Nash}}(2, m) = 2\lfloor m/2 \rfloor + 1$ proved under standard von Stengel non-degeneracy (allowing dominated columns of equal slope; `nash_2xm_upper_bound`, `staircase_beats_nash_ceiling`) for every $m \ge 3$.

3. **Exponential $\Theta(3^n)$ Separation Beating McMullen's Universal Nash Ceiling (`LogitQRE/AntiIdentity.lean`):**
   For every $n \ge 2$ and explicit $M > 0$, the anti-identity potential game $A = B = -M I_n$ (and hence every sufficiently small generic strictly non-degenerate perturbation) admits at least
   $$3^n - 2^{n+1} + 2 = \Theta(3^n)$$
   pairwise distinct, **strictly regular** ($\det J \ne 0$) Logit QREs (`anti_identity_at_least_3pow_n`), proved via a unified 6-variable $\frac{1}{2}$-Banach contraction and exact $2 \times 2$ Schur-complement regularity. Since $3 > \frac{3\sqrt{3}}{2} \approx 2.59808$, Logit QRE multiplicity exponentially surpasses McMullen's universal Nash upper bound $\mu_{\mathrm{Nash}}(n, n) = O((3\sqrt{3}/2)^n / \sqrt{n})$ for all $n \ge 3$ and beats even the raw base $(3\sqrt{3}/2)^n$ for every $n \ge 4$ (`anti_identity_beats_mcmullen_base`).

4. **Certified Small-Integer Witnesses (98 Regular Krawczyk Boxes in Pure Lean 4 + 532 QREs at 250 Digits):**

| Game Class | $\mu_{\mathrm{Nash}}$ | `#Nash` (Exact) | **Certified `#Logit-QRE`** | Lean 4.36.0 Pure Kernel | 250-Digit `mpmath.iv` |
|---|---:|---:|---:|:---:|:---:|
| $2 \times 2$ dom.-solvable | 3 | 1 | **3** (exact) | ✓ (`CertSmall.lean`) | ✓ |
| $2 \times 3$ dom.-solvable | 3 | 1 | **5** | ✓ (`CertSmall.lean`) | ✓ |
| $3 \times 3$ unique-Nash (`-56 I_3 ± RPS`) | 7 (Quint–Shubik 1997; Keiding 1997) | **1** | **13** | ✓ (`CertSmall.lean`) | ✓ |
| $3 \times 3$ globally non-degenerate | 7 (Quint–Shubik 1997; Keiding 1997) | 3 | **13** | ✓ (`CertSmall.lean`) | ✓ |
| $2 \times 2 \times 2$ symmetric Volunteer's Dilemma | 9 | 7 | **13** | ✓ (`CertSmall.lean`) | ✓ |
| $4 \times 4$ globally non-degenerate | 15 | 3 | **51** ($3.4\times$) | ✓ (`Cert4x4.lean`) | ✓ |
| $5 \times 5$ anti-identity (`-20 I_5`) | 31 | — | **181** ($5.8\times$) | covered by all-$n$ Thm 3 | ✓ |
| $6 \times 6$ block-product instantiation | $\le 111$ | — | **189** | paper Thm 5 (IFT) | ✓ |

5. **Global $\lambda$-Bifurcation Topology & Disconnected Isolas (Paper Section 7):**
   All **35/35** Moore–Spence fold bifurcations across five representative games are independently certified at 250 decimal digits (`mpmath.iv`, pairwise disjoint, residuals $\le 3.50 \times 10^{-246}$, contractions $q \le 9.44 \times 10^{-165}$), including two certified **disconnected isolas** (closed $S^1$ loops invisible to principal-branch continuation): one in a $2 \times 2$ strictly dominance-solvable game ($\lambda \in [0.4848, 107.9704]$) and one atop a triply-pleated principal branch in a $3 \times 3$ unique-Nash 9-QRE game ($\lambda \in [0.6012, 7.9815]$).

6. **Open Problems (Paper Section 9):**
   Exact values of $\mu_{\mathrm{QRE}}$ beyond $2 \times 2$ (including Conjecture 3.3, $\mu_{\mathrm{QRE}}(2, 3) = 5$), whether $\mu_{\mathrm{QRE}}(m, n)$ is finite for $(m, n) \ne (2, 2)$, and whether $\mu_{\mathrm{QRE}}(n, n)$ grows strictly faster than $\Theta(3^n)$ remain open.

---

## Repository Structure

- `lean/` — Complete pure-kernel Lean 4.36.0 + Mathlib formalization (8 library modules + `CheckAxioms.lean`; ~3 min on GitHub Actions `ubuntu-latest` CI including Mathlib cache retrieval and axiom audit):
  - `LogitQRE/Basic.lean`, `QRE2x2.lean`, `Staircase2xm.lean`, `AntiIdentity.lean`
  - `LogitQRE/IntervalExp.lean`, `KrawczykQRE.lean`, `CertSmall.lean`, `Cert4x4.lean`
  - `CheckAxioms.lean` — Audits all master theorems against `[propext, Classical.choice, Quot.sound]`.
- `verifier/verify_qre_250dps.py` — Standalone read-only 250-digit outward-rounded `mpmath.iv` verifier certifying all 532/532 Logit QREs, exact rational global von Stengel non-degeneracy, exact `#Nash` counts, and all 35/35 Moore–Spence fold bifurcations (~30s on GitHub Actions `ubuntu-latest` CI).
- `paper/` — Pure 7-bit ASCII LaTeX manuscript (`nash_logit_qre.tex`) and compiled PDF (`nash_logit_qre.pdf`).

---

## Verification

### 1. Lean 4.36.0 Kernel Verification & Axiom Audit (~3 min on GitHub Actions CI)

```bash
cd lean
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

### 2. Independent 250-Digit Outward-Rounded Interval Verifier (~30s on GitHub Actions CI)

```bash
python3 verifier/verify_qre_250dps.py
```

---

## License

MIT License (see `LICENSE`).
