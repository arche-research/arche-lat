# ArcheLat (`v1.0.0`)

**Pure-Integer Lean 4.36.0 Formal Verification & `#![no_std]` Prover/Verifier Reference Engine for Cyclotomic Lattice Folding, Tight Challenge Sets, Rényi-2 Blind Folding & `Northstar` KoalaBear Bridges**

- **Founder & Principal Architect:** Stella Tingjin Dong (Arche & Logos Research · Universal Axioms, Deterministic Causal Runtimes & Machine-Verified Systems · ORCID: [0009-0003-0636-4761](https://orcid.org/0009-0003-0636-4761))
- **Website & Commercial Inquiries:** [arche-research.org](https://arche-research.org) · [Logos (Universal Causal Runtime, Launching April 2027)](https://arche-research.org/#mandate) · [Enterprise & Grants](https://arche-research.org/#engage) · [`enterprise@arche-research.org`](mailto:enterprise@arche-research.org)
- **Toolchain:** Lean `v4.36.0` + Mathlib `v4.36.0` (`6,037` LOC, `68/68` foundationally audited declarations) & Rust `edition = "2021"` (`4,191` LOC, `#![no_std]`, `#![forbid(unsafe_code)]`, zero crate dependencies, zero IEEE-754 arithmetic)
- **License:** Dual-licensed under `Apache-2.0 OR MIT` ([`LICENSE-APACHE`](LICENSE-APACHE), [`LICENSE-MIT`](LICENSE-MIT))
- **Archival DOI:** [`10.5281/zenodo.25324727`](https://doi.org/10.5281/zenodo.25324727) (Concept DOI: [`10.5281/zenodo.25324726`](https://doi.org/10.5281/zenodo.25324726))
- **Technical Specification:** [`docs/ARCHELAT_TECHNICAL_NOTE.md`](docs/ARCHELAT_TECHNICAL_NOTE.md)

### Headline Impact (`Literature Baseline → ArcheLat v1.0.0`)

| Metric | Prior Literature Baseline | **`ArcheLat v1.0.0`** | Structural Gain |
| :--- | :--- | :--- | :--- |
| **ZK Blind Folding Depth & Latency** (*LatticeBlindFold*) | Statistical flooding `σ ≥ 2¹³⁸` · **`k = 28`** · `12.67 ms` | Pure-ℚ Rényi-2 `σ = 2²⁴` · **`k = 5`** · **`2.16 ms`** | **`5.60×` fewer Ajtai commits · `5.86×` faster** (`R₂ ≤ 16/15` over `2²⁰` rounds) |
| **Challenge Operator & $\beta_{\mathrm{SIS}}$ Slack** (*LatticeFold+*) | Naive Lemma 2.5 `128` op / `192` diff | **`C₆₄,₄₇`** (`47`/`94`) · **`C₁₂₈,₃₁`** (`31`/`62`) | **`2.72×–4.13×` tighter op · `2×–3×` tighter $\beta_{\mathrm{SIS}}$** |
| **High-Arity Folding Digits** (*Symphony*, `L=16, b=32`) | Lemma 2.5 overflows `k = 3` → **`k = 4`** | **`k = 3`** (`397 μs` Rust prover) | **`-25%` Ajtai digit commitments** |
| **Silent Cryptographic Traps & *Northstar* Bridge** | Full-splitting zero divisors · reducible $X^{12}-3$ over KoalaBear | CRT `37,248` units · Rabin tower $\mathbb{F}_{p^{12}}$ (`178 μs–13.4 ms`) | **`> 348b` soundness margin · `12/12` forgery probes rejected** |

## Orthogonal Verification Topology & Crypto-Agility (`Arche` Series I)

`ArcheLat` is **Pillar II** of [`Arche`](https://github.com/arche-research) Series I (`17,577` total Lean 4.36.0 LOC, `181/181` declarations audited strictly over `{propext, Classical.choice, Quot.sound}` — zero `sorry`, zero `Float`/`Real`, zero `native_decide`):

<p align="center">
  <a href="https://arche-research.org/#trilogy">
    <img src="https://raw.githubusercontent.com/arche-research/.github/main/assets/arche-trilogy-architecture.svg" alt="Arche Series I Orthogonal Verification Topology and Heterogeneous Crypto-Agility" width="100%" />
  </a>
</p>

| Pillar | Project | Orthogonal Domain | Mathematical Foundation & Cross-Pillar Bridge |
| :--- | :--- | :--- | :--- |
| **Pillar I** | [`ArcheFold`](https://github.com/arche-research/arche-fold) (`v1.1.0`) | Information-Theoretic Code-Based IOPP (`Folded-RS`) | KoalaBear $\mathbb{F}_{p^{12}}$ arc-sampled Folded-RS MCA (`5,465` LOC, `37/37` thms; $\leftrightarrow$ bridged to Pillar II via `Northstar`) |
| **Pillar II** | **[`ArcheLat`](https://github.com/arche-research/arche-lat)** *(this repo, `v1.0.0`)* | **Cyclotomic Lattice Folding & Verifiable FHE** | Cyclotomic $R_q = \mathbb{Z}_q[X]/(X^d+1)$, tight challenges (`4.13×`), Rényi-2 blinding (`k=28→5`, `5.86×` faster) & `Northstar` $\mathbb{F}_{p^{12}}$ bridge (`6,037` LOC, `68/68` decls) |
| **Pillar III** | [`ArcheFN`](https://github.com/arche-research/arche-fn) (`v1.0.0`) | NIST FIPS 206 Zero-Float Signatures (`FN-DSA`) | Zero-float `Q64.64` NTRU fixed-point signing (`2⁵⁵→2⁹⁶` sigs, `563/27.5 μs`, `6,075` LOC, `76/76` thms; $\leftrightarrow$ shares pure-$\mathbb{Q}$ Rényi-2 calculus with Pillar II) |

> **Architecture Note — Homologous Verification Kernel, Heterogeneous Crypto-Agility:** All three Series I pillars share one Lean 4.36.0 bare-kernel verification substrate while decoupling hardness assumptions. In the **Nominal Performance Regime** (`Lattice + Code-Based IOPP`), `ArcheFN` + `ArcheLat` + `ArcheFold` maximize bandwidth and latency efficiency. In a **Lattice-Fallback Regime** (`Lattice-Free: Code + Hash`), because **`ArcheFold` itself is information-theoretically sound—assuming neither lattices nor hashes in its core proof** (symmetric hashing enters only via Merkle/Fiat–Shamir SNARK compilation)—systems can decouple `ArcheLat` and `ArcheFN` while retaining the same Lean 4 trust base and pairing `ArcheFold` with hash-based signature primitives.

## Overview

`ArcheLat` is a clean-room, pure-integer and pure-rational (`ℕ`, `ℤ`, `ℚ`, `ZMod`, `Polynomial`, and `Field` only, with zero IEEE-754 approximations and zero unproved obligations) Lean 4.36.0 formalization and executable `#![no_std]` Rust reference engine (`rust/arche-lat-core`) for power-of-two cyclotomic lattice folding over $R_d = \mathbb{Z}[X]/(X^d + 1)$ and $R_{d,q} = (\mathbb{Z}/q\mathbb{Z})[X]/(X^d + 1)$.

### Four Cryptographic Bottlenecks Resolved in `ArcheLat v1.0.0`

1. **Tight `> 128`-Bit Cyclotomic Challenge Sets (`C_{64, 47}` & `C_{128, 31}`) vs. `LatticeFold+` Lemma 2.5 `β_SIS` Blowup**
   `ArcheLat/Bounds/TightChallengeSets.lean` proves (`d64_ternary_insufficient_for_128bit`) why ternary challenges $\{-1, 0, 1\}^{64}$ cannot reach 128-bit entropy at $d = 64$ ($3^{64} < 2^{102}$), forcing `LatticeFold+` (`ePrint 2025/247`, Sec. 5.3) into $\bar{S} = \{-1, 0, 1, 2\}^{64}$ with naive dimension-based operator bounds $128$ and difference slack $192$. Using the exact $\ell_1 \to \ell_\infty$ negacyclic operator inequality $\|c \cdot b\|_\infty \le \|c\|_1 \|b\|_\infty$, `ArcheLat` certifies:
   - **`C_{64, 47}`** (`d64_bounded_l1_challenge_set_cert`): $\{c \in R_{64} : \|c\|_\infty \le 2 \land \|c\|_1 \le 47\}$ achieves $|C_{64,47}| > 2^{128}$, cuts multiplication growth by **$2.72\times$** ($128 \to 47$), cuts two-fork extraction slack by **$2.04\times$** ($192 \to 94$, so $\beta_{\mathrm{SIS}} < \beta_{\mathrm{SIS,loose}} / 2$), and is sampled **uniformly** in `arche-lat-core` via a compile-time 192-bit dynamic-programming rank/unrank table.
   - **`C_{128, 31}`** (`d128_sparse_ternary_w31_challenge_set_cert`): $\{c \in R_{128} : \|c\|_\infty \le 1 \land \|c\|_1 = 31\}$ achieves $|C_{128,31}| = \binom{128}{31} 2^{31} > 2^{129}$, cuts multiplication growth by **$4.13\times$** ($128 \to 31$), cuts extraction slack to $62$ ($\beta_{\mathrm{SIS}} < \beta_{\mathrm{SIS,loose}} / 3$), and quadruples two-digit monomial range capacity ($64^2 = 4 \cdot 32^2$).
   - **High-Arity `Symphony` Depth Savings** (`high_arity_symphony_decomp_savings`): At arity $L = 3$ ($b = 16$) and high arity $L = 16$ ($b = 32$), both `C_{64, 47}` and `C_{128, 31}` fit inside $k = 3$ balanced digits ($12{,}032 \le 16{,}912$ and $7{,}936 \le 16{,}912$), whereas Lemma 2.5 ($32{,}768 > 16{,}912$) overflows $k = 3$ and forces $k = 4$.

2. **The Full-Splitting NTT vs. Challenge-Invertibility Obstruction on 31-Bit Primes**
   `ArcheLat/Obstructions/SplittingZeroDivisor.lean` proves that whenever $q < 2^d$ splits $X^d + 1$ into linear factors (`q == 1 mod 2d`), short binary $\{0, 1\}$ challenges collide into nonzero zero divisors (`fully_splitting_binary_zero_divisor_of_lt_pow`), exhibiting an explicit kernel-checked weight-4 binary collision over 31-bit KoalaBear $p = 2{,}130{,}706{,}433$ at $d = 64$ (`koalabear_d64_sparse_binary_zero_divisor`), paired with a constructive partial-splitting CRT strong-sampling invertibility theorem (`irreducible_factor_small_deg_invertible`, `partial_splitting_d64_q193_small_deg_invertible`).

3. **Pure-Rational Rényi-2 Blind Folding (`5.6×` Decomposition Depth & `5.86×` Prover Speedup)**
   `ArcheLat/Folding/BlindFoldRenyi.lean` proves (`stat_distance_blinding_depth_blowup`) that 128-bit statistical flooding ($\sigma_{\mathrm{stat}} \ge 2^{128} B_w = 2^{138}$ at $B_w = 2^{10}$) forces $k_{\mathrm{stat}} \ge 28$ balanced base-$32$ digit layers, explaining the proof-size expansion in `LatticeBlindFold` (`ePrint 2026/1857`). Replacing statistical flooding with Rényi-2 blinding at $\sigma_{\mathrm{renyi}} = 2^{14} B_w = 2^{24}$ (`renyi2_blinding_saves_decomp_depth`, `blinded_monomial_range_soundness`) cancels the first-order shift identically, keeps cumulative divergence across $T_{\mathrm{fold}} = 2^{20}$ rounds strictly below $1 + 2^{-3} < 2$ ($< 1$ bit loss), and compresses base-$32$ witness depth from **$k_{\mathrm{stat}} = 28$ down to $k_{\mathrm{renyi}} = 5$** ($5.60\times$ fewer digit commitments, **$5.86\times$** measured end-to-end Rust prover speedup).

4. **`Northstar` Univariate Negacyclic Coefficient $\leftrightarrow$ NTT Sumcheck Bridge over KoalaBear $\mathbb{F}_{p^{12}}$**
   `ArcheLat/Bridge/NorthstarNegacyclic.lean` formalizes the `Northstar` (`arXiv:2611.34417`, FC 2027) univariate sumcheck equivalence over twisted negacyclic cosets (`aurora_univariate_sumcheck_iff`, `northstar_univariate_sumcheck_completeness`, `northstar_soundness_root_bound`) and certifies $> 348$-bit soundness margin at $N = 2^{20}$ over degree-12 extensions of KoalaBear (`northstar_koalabear_ext12_bridge_cert`). In `rust/arche-lat-core/src/northstar.rs`, compile-time Rabin irreducibility verification constructs the tower $\mathbb{F}_{p^4} = \mathbb{F}_p[u]/(u^4 - 3)$ and $\mathbb{F}_{p^{12}} = \mathbb{F}_{p^4}[v]/(v^3 - v - 4)$ (automatically rejecting reducible cubics $c \in \{1, 2, 3\}$ and avoiding the reducible binomial trap $X^{12} - 3$ since $\gcd(3, p - 1) = 1$).

## Repository Architecture

```text
arche-lat/
├── ArcheLat.lean                                   # Root Lean 4.36.0 umbrella module (13 LOC)
├── ArcheLat/
│   ├── Ring/Negacyclic.lean                        # Module 1: Z[X]/(X^d+1), CycMod, exact l_1/l_inf/l_2^2 bounds (1,103 LOC)
│   ├── Obstructions/SplittingZeroDivisor.lean      # Module 2: KoalaBear d=64 zero-divisor & partial-splitting CRT (1,053 LOC)
│   ├── RangeProof/MonomialTable.lean               # Module 3: Monomial constant-term extraction & balanced base-b (634 LOC)
│   ├── Folding/RelaxedExtraction.lean              # Module 4: Ajtai commitment, 2-fork MSIS extraction, IVC trajectory (610 LOC)
│   ├── Bounds/TightChallengeSets.lean              # Module 5: C_{64,47} & C_{128,31} combinatorics & beta_SIS tightening (745 LOC)
│   ├── Folding/BlindFoldRenyi.lean                 # Module 6: Pure-Q Renyi-2 kernel & k=28 -> k=5 blind folding (453 LOC)
│   ├── Bridge/NorthstarNegacyclic.lean             # Module 7: Northstar univariate Coeff <-> NTT sumcheck & F_{p^12} (656 LOC)
│   ├── EndToEnd/ArcheLatCert.lean                  # Module 8: L-arity Symphony folding, blinded range & v1.0.0 certs (664 LOC)
│   └── AxiomAudit.lean                             # Transitive #print axioms audit across all 68 declarations (106 LOC)
├── rust/arche-lat-core/
│   ├── Cargo.toml                                  # Zero-dependency #![no_std] crate manifest (v1.0.0)
│   ├── src/
│   │   ├── lib.rs                                  # #![no_std] #![forbid(unsafe_code)] exports & KoalaBear constants (46 LOC)
│   │   ├── ring.rs                                 # CycPoly<D>, CycMod<D>, XGCD inverter, KoalaBear witness (581 LOC)
│   │   ├── monomial.rs                             # Signed monomial check, ct(u * psi) extraction, base-32 decomp (232 LOC)
│   │   ├── challenges.rs                           # FIPS 202 SHAKE256, U192 DP C_{64,47} & SampleInBall C_{128,31} (524 LOC)
│   │   ├── folding.rs                              # Ajtai commit, L-arity fold, 2-fork MSIS, k=5 vs k=28 blind fold (550 LOC)
│   │   └── northstar.rs                            # Rabin-certified KoalaBear Fp4/Fp12 & O(N log N) Northstar engine (1,162 LOC)
│   └── tests/parity_and_bench.rs                   # Lean 4 parity suite, 12 adversarial probes & release benchmarks (1,085 LOC)
├── docs/ARCHELAT_TECHNICAL_NOTE.md                 # Formal IACR ePrint-style cryptographic specification
├── CITATION.cff                                    # Citation File Format 1.2.0 metadata
├── LICENSE-APACHE                                  # Apache License 2.0
└── LICENSE-MIT                                     # MIT License
```

## All 68 Foundationally Audited Lean 4.36.0 Declarations

Every declaration below is audited in [`ArcheLat/AxiomAudit.lean`](ArcheLat/AxiomAudit.lean) and depends **strictly** on subsets of `{propext, Classical.choice, Quot.sound}`.

| # | Module | Declaration | Formal Guarantee |
|---:|:---|:---|:---|
| 1 | `Ring.Negacyclic` | `CycPoly.instCommRing` | Commutative ring instance on `CycPoly d` over `ℤ` |
| 2 | `Ring.Negacyclic` | `CycPoly.cycPolyEquivIntQuot` | Ring isomorphism `CycPoly d ≃+* ℤ[X] / (X^d + 1)` |
| 3 | `Ring.Negacyclic` | `CycPoly.negacyclicMul_coeff_eq_sum` | Closed-form signed negacyclic convolution formula |
| 4 | `Ring.Negacyclic` | `CycPoly.negacyclicMul_linf_le_l1_mul_linf` | Sharp operator inequality `‖a * b‖_∞ ≤ ‖a‖_1 * ‖b‖_∞` |
| 5 | `Ring.Negacyclic` | `CycPoly.negacyclicMul_linf_le_dim_mul_linf` | Naive dimension bound `‖a * b‖_∞ ≤ d * ‖a‖_∞ * ‖b‖_∞` |
| 6 | `Ring.Negacyclic` | `CycPoly.negacyclicMul_l2Sq_le_l1Sq_mul_l2Sq` | Euclidean operator bound `‖a * b‖_2^2 ≤ ‖a‖_1^2 * ‖b‖_2^2` |
| 7 | `Ring.Negacyclic` | `CycPoly.signedMonomial_mul_isometry` | Exact `l_∞`, `l_1`, `l_2^2` norm preservation by `±X^k` |
| 8 | `Obstructions.SplittingZeroDivisor` | `CycMod.zero_divisor_of_evalAtRoot_eq_zero` | Vanishing at `ζ^d = -1` produces a nonzero zero divisor in `CycMod d q` |
| 9 | `Obstructions.SplittingZeroDivisor` | `CycMod.fully_splitting_short_zero_divisor` | 2-sparse `X - ζ` is a nonzero non-unit in fully-splitting `R_q` |
| 10 | `Obstructions.SplittingZeroDivisor` | `CycMod.modReduction_ne_zero_of_linfNorm_lt` | Nonzero `z` with `‖z‖_∞ < q` remains nonzero modulo `q` |
| 11 | `Obstructions.SplittingZeroDivisor` | `CycMod.fully_splitting_binary_zero_divisor_of_lt_pow` | Distinct `{0, 1}` challenges collide into zero divisors whenever `q < 2^d` |
| 12 | `Obstructions.SplittingZeroDivisor` | `CycMod.koalabearPrime_prime` | Lucas primality certificate for `p = 2,130,706,433` |
| 13 | `Obstructions.SplittingZeroDivisor` | `CycMod.koalabearZeta64_pow_64` | `699882112^64 ≡ -1 (mod 2130706433)` |
| 14 | `Obstructions.SplittingZeroDivisor` | `CycMod.koalabear_d64_sparse_binary_zero_divisor` | Weight-4 binary challenge zero-divisor witness over KoalaBear at `d = 64` |
| 15 | `Obstructions.SplittingZeroDivisor` | `CycMod.crt_invertible_of_all_factors_nonzero` | Complete CRT unit characterization across irreducible factors of `X^d + 1` |
| 16 | `Obstructions.SplittingZeroDivisor` | `CycMod.irreducible_factor_small_deg_invertible` | Every nonzero polynomial of `natDegree < k_0` is invertible in `CycMod d q` |
| 17 | `Obstructions.SplittingZeroDivisor` | `CycMod.short_challenge_supported_below_k0_invertible` | Short integer challenges supported below `k_0` project to units in `R_q` |
| 18 | `Obstructions.SplittingZeroDivisor` | `CycMod.partial_splitting_d64_q193_small_deg_invertible` | 32 irreducible quadratics mod `q = 193` make all nonzero `c_0 + c_1 X` units |
| 19 | `RangeProof.MonomialTable` | `RangeProof.constCoeff_mul_negacyclicConj` | Universal dot-product identity `ct(a * conj(b)) = ∑ a_i b_i` |
| 20 | `RangeProof.MonomialTable` | `RangeProof.constCoeff_mul_negacyclicConj_eq_l2NormSq` | Quadratic constant-term identity `ct(a * conj(a)) = ‖a‖_2^2` |
| 21 | `RangeProof.MonomialTable` | `RangeProof.monomial_table_extract_exact` | `ct(encodeRangeInt d v * dualTablePoly d) = v` for all `\|v\| < d` |
| 22 | `RangeProof.MonomialTable` | `RangeProof.monomial_table_extract_mod_unique` | Collision-free mod-`q` range extraction whenever `2 * d ≤ q` |
| 23 | `RangeProof.MonomialTable` | `RangeProof.monomial_iff_l2Sq_le_one` | Bit-free characterization `a ∈ M_d^± ↔ ‖a‖_2^2 ≤ 1` |
| 24 | `RangeProof.MonomialTable` | `RangeProof.monomial_iff_constCoeff_conj_le_one` | Ring characterization `a ∈ M_d^± ↔ ct(a * conj(a)) ≤ 1` |
| 25 | `RangeProof.MonomialTable` | `RangeProof.balanced_base_b_decomp_exact` | Lossless `k`-digit balanced base-`b` reset (`‖D_j‖_∞ ≤ b / 2`) |
| 26 | `RangeProof.MonomialTable` | `RangeProof.tight_l1_saves_decomp_depth` | `4×` operator tightening at `d = 64, τ = 16` saves `1` base-`16` digit |
| 27 | `Folding.RelaxedExtraction` | `Folding.cyclotomic_two_fork_relaxed_extraction` | Exact two-fork relaxed & unrelaxed extraction with `l_1`-tight bounds |
| 28 | `Folding.RelaxedExtraction` | `Folding.ajtai_collision_yields_short_msis` | Short non-trivial Module-SIS solution from colliding openings (`2 * B < q`) |
| 29 | `Folding.RelaxedExtraction` | `Folding.multi_round_folding_norm_bound` | Uniform `r`-independent IVC/PCD norm stability across arbitrary rounds |
| 30 | `Folding.RelaxedExtraction` | `Folding.ivc_d64_b16_k3_tau16_steady_state` | Minimal `k = 3` steady-state IVC certificate (`B_steady = 512 ≤ 2184`) |
| 31 | `Bounds.TightChallengeSets` | `Bounds.card_boxFinset` | `#(boxFinset d B) = (2 * B + 1)^d` |
| 32 | `Bounds.TightChallengeSets` | `Bounds.d64_ternary_insufficient_for_128bit` | `3^64 < 2^102` ternary entropy deficit vs. `\|S_bar\| = 4^64 = 2^128` |
| 33 | `Bounds.TightChallengeSets` | `Bounds.sum_shells_le_card_boundedL1Finset` | Disjoint multinomial shell cardinality lower bound for `boundedL1Finset` |
| 34 | `Bounds.TightChallengeSets` | `Bounds.d64_bounded_l1_challenge_set_cert` | `2^128 < \|C_{64,47}\|` with `47` / `94` bounds (`2.72×` / `2.04×` tighter) |
| 35 | `Bounds.TightChallengeSets` | `Bounds.card_sparseTernaryFinset` | Exact `Finset` bijection `#(sparseTernaryFinset d w) = C(d, w) * 2^w` |
| 36 | `Bounds.TightChallengeSets` | `Bounds.d128_sparse_ternary_w31_challenge_set_cert` | `2^129 < \|C_{128,31}\|` with `31` / `62` bounds (`4.13×` tighter) & `4×` table range |
| 37 | `Bounds.TightChallengeSets` | `Bounds.latticefold_plus_eq28_and_beta_sis_tightening` | `LatticeFold+` Eq. (28) audit & `β_SIS < β_loose / 2` (`C_{64,47}`), `/ 3` (`C_{128,31}`) |
| 38 | `Folding.BlindFoldRenyi` | `Folding.renyi2_eq_one_add_chi2` | Exact Pearson `χ^2` identity `R_2(P \|\| Q) = 1 + ∑ Q * (P/Q - 1)^2` |
| 39 | `Folding.BlindFoldRenyi` | `Folding.renyi2_ge_one` | Pure-rational nonnegativity `1 ≤ R_2(P \|\| Q)` |
| 40 | `Folding.BlindFoldRenyi` | `Folding.renyi2_quadratic_cancellation` | First-order cancellation `\|P/Q - 1\| ≤ η → R_2(P \|\| Q) ≤ 1 + η^2` |
| 41 | `Folding.BlindFoldRenyi` | `Folding.renyi2_event_bound` | Lagrange sum-of-squares security bound `P(E)^2 ≤ R_2(P \|\| Q) * Q(E)` |
| 42 | `Folding.BlindFoldRenyi` | `Folding.renyi2_prod_multiplicative` | Exact tensor multiplicativity across independent product steps |
| 43 | `Folding.BlindFoldRenyi` | `Folding.one_add_pow_le_inv_one_sub` | Rational exponential bound `(1 + x)^n ≤ 1 / (1 - n * x)` |
| 44 | `Folding.BlindFoldRenyi` | `Folding.balancedCapacity_lt_pow` | `balancedCapacity b k < b^k` for all `b ≥ 2` |
| 45 | `Folding.BlindFoldRenyi` | `Folding.stat_distance_blinding_depth_blowup` | `σ_stat ≥ 2^138` overflows every `k < 28` at `b = 32`, forcing `k_stat ≥ 28` |
| 46 | `Folding.BlindFoldRenyi` | `Folding.renyi2_blinding_saves_decomp_depth` | `σ_renyi = 2^24` compresses `k = 28 -> 5` (`5.6×`) with `R_2^(2^20) ≤ 1 + 2^(-3) < 2` |
| 47 | `Folding.BlindFoldRenyi` | `Folding.renyi2_multi_round_2pow20_divergence_lt_two` | Distributional `2^20`-round Rényi-2 divergence bound `< 2` for `η ≤ 2^(-12)` |
| 48 | `Bridge.NorthstarNegacyclic` | `Bridge.nodal_H_eq_X_pow_sub_one` | Vanishing polynomial `∏_{j < N} (X - ω^j) = X^N - 1` on `H` |
| 49 | `Bridge.NorthstarNegacyclic` | `Bridge.natCast_N_ne_zero` | Automatic invertibility `(N : F) ≠ 0` from distinct `N`-th roots |
| 50 | `Bridge.NorthstarNegacyclic` | `Bridge.sum_nodeH_pow_eq_zero` | Power-sum orthogonality `∑_{j < N} (ω^j)^k = 0` for `0 < k < N` |
| 51 | `Bridge.NorthstarNegacyclic` | `Bridge.sum_eval_on_H_eq_mul_mod_coeff_zero` | `∑_{j < N} P(ω^j) = N * (P %ₘ (X^N - 1)).coeff 0` |
| 52 | `Bridge.NorthstarNegacyclic` | `Bridge.aurora_univariate_sumcheck_iff` | `∑_{j < N} P(ω^j) = 0 ↔ P = X * R + (X^N - 1) * Q` with `deg(R) < N - 1` |
| 53 | `Bridge.NorthstarNegacyclic` | `Bridge.coeffSideClaim_eq_sum_negacyclicEval` | Exact coefficient-domain vs. twisted negacyclic NTT evaluation duality |
| 54 | `Bridge.NorthstarNegacyclic` | `Bridge.northstar_univariate_sumcheck_completeness` | Perfect Northstar univariate sumcheck completeness for every challenge `α` |
| 55 | `Bridge.NorthstarNegacyclic` | `Bridge.northstar_soundness_root_bound` | Discrepancy root bound `≤ N - 1 ≤ 3N - 3` against any false NTT table |
| 56 | `Bridge.NorthstarNegacyclic` | `Bridge.northstar_koalabear_ext12_bridge_cert` | `(3 * 2^20 - 3) * 2^128 * 2^220 < 2130706433^12` (`> 348`-bit margin) |
| 57 | `EndToEnd.ArcheLatCert` | `EndToEnd.modVec_foldLinear` | Modular projection homomorphism across `L`-arity `foldLinear` |
| 58 | `EndToEnd.ArcheLatCert` | `EndToEnd.ajtaiCommit_foldLinear_hom` | `CycMod d q`-homomorphic Ajtai verification for `L`-to-1 linear folding |
| 59 | `EndToEnd.ArcheLatCert` | `EndToEnd.foldLinear_linf_bound_tight` | Exact `L`-arity `l_∞` growth bound `(∑_{l < L} ‖c_l‖_1) * B_w` |
| 60 | `EndToEnd.ArcheLatCert` | `EndToEnd.foldLinear_c64_47_bound` | `L`-arity folding under `C_{64,47}` bounded by `L * 47 * B_w` |
| 61 | `EndToEnd.ArcheLatCert` | `EndToEnd.foldLinear_c128_31_bound` | `L`-arity folding under `C_{128,31}` bounded by `L * 31 * B_w` |
| 62 | `EndToEnd.ArcheLatCert` | `EndToEnd.foldLinear_l2Sq_bound_tight` | Cauchy-Schwarz `L`-arity quadratic bound `L * ∑ ‖c_l‖_1^2 * ‖w_l‖_2^2` |
| 63 | `EndToEnd.ArcheLatCert` | `EndToEnd.high_arity_symphony_decomp_savings` | `L = 3` (`b = 16`) & `L = 16` (`b = 32`) save `1` digit (`k = 3` vs. `k = 4`) |
| 64 | `EndToEnd.ArcheLatCert` | `EndToEnd.blinded_monomial_range_soundness` | Unified `k = 5` Rényi-2 blind decomposition + monomial extraction + `R_2 < 2` |
| 65 | `EndToEnd.ArcheLatCert` | `EndToEnd.blinded_c64_47_two_fork_msis_cert` | Tight `94 * B_fold` extraction & `188 * B_fold` short MSIS under `C_{64,47}` |
| 66 | `EndToEnd.ArcheLatCert` | `EndToEnd.blinded_c128_31_two_fork_msis_cert` | Tight `62 * B_fold` extraction & `124 * B_fold` short MSIS under `C_{128,31}` |
| 67 | `EndToEnd.ArcheLatCert` | `EndToEnd.archelat_v1_d64_c64_47_end_to_end_cert` | End-to-end `d = 64, C_{64,47}` + `k = 5` Rényi-2 + KoalaBear `F_{p^12}` capstone |
| 68 | `EndToEnd.ArcheLatCert` | `EndToEnd.archelat_v1_d128_c128_31_end_to_end_cert` | End-to-end `d = 128, C_{128,31}` + `k = 5` Rényi-2 + KoalaBear `F_{p^12}` capstone |

## `#![no_std]` Rust Prover/Verifier Reference Engine (`rust/arche-lat-core`)

`arche-lat-core` (`v1.0.0`) implements every algebraic operator from `ArcheLat` with `#![no_std]`, `#![forbid(unsafe_code)]`, empty `[dependencies]`, zero IEEE-754 types, a self-contained NIST FIPS 202 `SHAKE256` XOF, exact DP/SampleInBall uniform challenge samplers, and 12 adversarial soundness/forgery regression probes.

### Measured Release Comparative Benchmarks (`rustc 1.100.0 --release`, Apple Silicon)

#### 1. Challenge-Set Operator & Difference-Slack Audit (`1,000` `SHAKE256` Pairs, `‖w‖_∞ = 1,024`)

| Challenge Family | Ring Dim `d` | Entropy | Worst-Case `‖c‖_op` / `‖C - C‖_op` | Empirical Mean / Max `‖c‖_1` | Empirical Max `‖c_1 - c_2‖_1` | Empirical Max `‖c * w‖_∞` | Sample + 2 Muls (`us`) |
| :--- | ---: | :--- | ---: | ---: | ---: | ---: | ---: |
| `LatticeFold+` `S_bar = {-1,0,1,2}^64` | `64` | `128.00` bits | `128` / `192` | `64.08` / `81` | `108` | `62,464` | `20.10` (`20,095 ns`) |
| **`ArcheLat` `C_{64, 47}` (DP Uniform)** | `64` | `> 128` bits | **`47` / `94`** (`2.72×` / `2.04×` tighter) | `46.28` / `47` | `86` | **`34,816`** | **`19.23`** (`19,233 ns`) |
| **`ArcheLat` `C_{128, 31}` (`SampleInBall`)** | `128` | `> 129.6` bits | **`31` / `62`** (`4.13×` / `3.10×` tighter) | `31.00` / `31` | `62` | **`25,600`** | `32.46` (`32,462 ns`) |

#### 2. Rényi-2 Blind Folding (`k = 5`) vs. Statistical Flooding (`k = 28`) (`d = 64, κ = 2, n = 4, b = 32, B_w = 1,024`)

| Blinding Regime | Blinding Scale `σ` | Base-32 Digit Vectors `k` | Ajtai Digit Commitments | Prover + Monomial Check + Commit Latency | Compression / Speedup |
| :--- | :--- | ---: | ---: | ---: | :--- |
| Statistical Flooding Baseline | `2^138` (`2^128 * B_w`) | `28` | `28` | `12,668 us` (`12,667,724 ns`) | `1.00×` baseline |
| **`ArcheLat` Rényi-2 Blind Folding** | **`2^24` (`2^14 * B_w`)** | **`5`** | **`5`** | **`2,162 us` (`2,161,545 ns`)** | **`5.60×` fewer commitments, `5.86×` faster** |

#### 3. Cyclotomic Ring, `Symphony` `L = 16` Folding & `Northstar` KoalaBear `F_{p^12}` Sumcheck

*Note: Verifier timings measure an uncached Transparent Parity Verifier performing full algebraic recomputation for differential soundness auditing, prior to outer PCS compression via `ArcheFold`.*

| Operation / Protocol | Parameters | Prover / Op Latency | Verifier Latency | Algebraic Guarantee |
| :--- | :--- | ---: | ---: | :--- |
| `CycPoly<64>::mul_negacyclic` | `d = 64`, exact `i128` | `9.96 us` (`9,956 ns`) | — | Exact `Z[X]/(X^64 + 1)` |
| `CycPoly<128>::mul_negacyclic` | `d = 128`, exact `i128` | `41.82 us` (`41,823 ns`) | — | Exact `Z[X]/(X^128 + 1)` |
| `Symphony` `L = 16` High-Arity Fold | `d = 64, κ = 2, n = 4, C_{64,47}` | `397 us` (`397,162 ns`) | `843 us` (`842,814 ns`) | `‖w_fold‖_∞ ≤ 12,032 ≤ 16,912` (`k = 3`) |
| `Northstar` Sumcheck (`N = 64`) | KoalaBear `F_{p^12}` (`c = 4`) | `178 us` (`178,033 ns`) | `263 us` (`263,297 ns`) | `P_α = X R + (X^64 - 1) Q`, `deg(R) < 63` |
| `Northstar` Sumcheck (`N = 256`) | KoalaBear `F_{p^12}` (`c = 4`) | `765 us` (`765,994 ns`) | `1,015 us` (`1,015,155 ns`) | `P_α = X R + (X^256 - 1) Q`, `deg(R) < 255` |
| `Northstar` Sumcheck (`N = 1024`) | KoalaBear `F_{p^12}` (`c = 4`) | `3,168 us` (`3,168,705 ns`) | `4,061 us` (`4,061,569 ns`) | `P_α = X R + (X^1024 - 1) Q`, `deg(R) < 1023` |
| `Northstar` Sumcheck (`N = 4096`) | KoalaBear `F_{p^12}` (`c = 4`) | `13,403 us` (`13,403,283 ns`) | `16,061 us` (`16,061,341 ns`) | `P_α = X R + (X^4096 - 1) Q`, `deg(R) < 4095` |

## Offline Reproduction & Foundational Axiom Audit

```bash
# 1. Build all 8 Lean 4.36.0 proof modules and run strict warning-as-error axiom audit (68/68 declarations)
lake build
lake env lean -DwarningAsError=true ArcheLat/EndToEnd/ArcheLatCert.lean
lake env lean -DwarningAsError=true ArcheLat/AxiomAudit.lean

# 2. Build and run the zero-dependency #![no_std] Rust parity suite, 12 adversarial probes & release benchmarks
cargo build --manifest-path rust/arche-lat-core/Cargo.toml --offline --release
cargo test --manifest-path rust/arche-lat-core/Cargo.toml --offline
cargo test --manifest-path rust/arche-lat-core/Cargo.toml --offline --release -- --nocapture
```

Every declaration audited by `lake env lean -DwarningAsError=true ArcheLat/AxiomAudit.lean` reports strictly subsets of Lean's foundational axioms:
```text
'ArcheLat.<declaration_name>' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Primary Bibliography

1. Dan Boneh and Binyi Chen, *LatticeFold+: Faster, Simpler, Shorter Lattice-Based Folding for Succinct Proof Systems*, Advances in Cryptology -- CRYPTO 2025 / IACR Cryptology ePrint Archive `2025/247`, 2025.
2. Binyi Chen, *Symphony: Scalable SNARKs in the Random Oracle Model from Lattice-Based High-Arity Folding*, IACR Cryptology ePrint Archive `2025/1905` (ASIACRYPT 2026), 2025.
3. Wilson Nguyen and Srinath Setty, *Neo: Lattice-based folding scheme for CCS over small fields and pay-per-bit commitments*, IACR Cryptology ePrint Archive `2025/294` (and *SuperNeo*, `2026/242`), 2025--2026.
4. Luca Dall'Ava, *LatticeBlindFold: A Lattice-Based Analogue of NovaBlindFold*, IACR Cryptology ePrint Archive `2026/1857`, September 2026.
5. Yeoh Wei Zhu, Shaltiel Eloul, Yash Satsangi, and Rob Otter, *Northstar: Efficient Verifiable Negacyclic Polynomial Arithmetic with Applications to Encrypted Lattice-based Multi-Asset ERC-20 and Verifiable FHE*, `arXiv:2611.34417` (Financial Cryptography and Data Security -- FC 2027), November 2026.

## Enterprise Licensing, Custom Formal Verification & Grants

The reference Lean 4 proofs and portable scalar `#![no_std]` Rust engine in this repository are dual-licensed under `Apache-2.0 OR MIT`. For commercial deployment, protocol audits, `Logos` Early Access (April 2027), or milestone sponsorship, engage **Arche & Logos Research** directly:

- **Custom Formal Verification & Protocol Mechanization:** Zero-`sorry` Lean 4 verification for cyclotomic folding schemes, Module-SIS/LWE parameter certification, and verifiable FHE circuits.
- **Commercial SIMD/GPU Backends & Enterprise SLAs:** Production-hardened `AVX-512` / `NEON` / `Metal` / `CUDA` lattice-folding backends, `wasm32` client verifiers, and commercial support/indemnification packages.
- **Public-Goods Ecosystem Grants:** Direct sponsorship for Milestones M1–M4 in [`docs/ARCHELAT_TECHNICAL_NOTE.md`](docs/ARCHELAT_TECHNICAL_NOTE.md) (ZK-IVC prover + outer PCS, QROM Fiat-Shamir Lean proofs, verifiable FHE/ERC-20, and hardware-accelerated `ArcheLat-CAVP`).
- **Contact:** [arche-research.org/#engage](https://arche-research.org/#engage) · Enterprise & Licensing: [`enterprise@arche-research.org`](mailto:enterprise@arche-research.org) · Grants: [`grants@arche-research.org`](mailto:grants@arche-research.org) · Security: [`security@arche-research.org`](mailto:security@arche-research.org)

## Citation

Metadata is provided in [`CITATION.cff`](CITATION.cff) (CFF 1.2.0):

```bibtex
@software{dong2026archelat,
  author       = {Dong, Stella Tingjin},
  title        = {{ArcheLat}: Pure-Integer Lean 4 Verification and \#![no\_std] Reference Engine for Cyclotomic Lattice Folding, Renyi-2 Blind Folding, and Negacyclic {NTT} Sumcheck Bridges},
  version      = {1.0.0},
  year         = {2026},
  month        = dec,
  doi          = {10.5281/zenodo.25324727},
  url          = {https://github.com/arche-research/arche-lat},
  note         = {Independent Researcher, ORCID: 0009-0003-0636-4761},
  license      = {Apache-2.0 OR MIT}
}
```

## License

Copyright (c) 2026 Stella Tingjin Dong.

Dual-licensed under either the [Apache License, Version 2.0](LICENSE-APACHE) or the [MIT License](LICENSE-MIT), at your option.
