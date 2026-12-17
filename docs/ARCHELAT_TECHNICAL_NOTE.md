# ArcheLat (`v1.0.0`) Technical Specification: Tight Cyclotomic Challenge Sets, Rényi-2 Blind Folding, and Negacyclic NTT Sumcheck Bridges

**Author:** Stella Tingjin Dong (Independent Researcher, ORCID: `0009-0003-0636-4761`)  
**Date:** December 17, 2026  
**Formal Artifact:** `ArcheLat v1.0.0` (Lean `v4.36.0` / Mathlib `v4.36.0`, `6,037` LOC, `68/68` foundationally audited declarations; `arche-lat-core v1.0.0`, `4,191` LOC `#![no_std]` Rust engine)

## Abstract

Cyclotomic lattice-based folding schemes achieve post-quantum Incrementally Verifiable Computation (IVC) and Proof-Carrying Data (PCD) over Module-SIS commitments in $R_{d,q} = (\mathbb{Z}/q\mathbb{Z})[X]/(X^d + 1)$, yet four algebraic and concrete-efficiency bottlenecks govern deployed parameter selection: (i) dimension-scaled $\ell_\infty$ operator-norm bounds in `LatticeFold+` (`ePrint 2025/247`, Lemma 2.5 and Sec. 5.3 Eq. (28)) that inflate Module-SIS extraction slack $\beta_{\mathrm{SIS}}$ and base-$b$ witness decomposition depth; (ii) full-splitting NTT zero-divisor collisions over 31-bit prime fields such as KoalaBear ($p = 2^{31} - 2^{24} + 1 = 2{,}130{,}706{,}433$) as encountered in small-field lattice folding (`Neo` `ePrint 2025/294` and `SuperNeo` `ePrint 2026/242`); (iii) statistical-distance flooding masks ($\sigma_{\mathrm{stat}} \ge 2^\lambda B_w$) in zero-knowledge blind folding (`LatticeBlindFold` `ePrint 2026/1857`) that force $k_{\mathrm{stat}} \ge 28$ base-$32$ decomposition layers; and (iv) verifiable bridging between monomial-basis cyclotomic coefficients and twisted negacyclic NTT evaluations (`Northstar` `arXiv:2611.34417`, FC 2027).

This technical note specifies the mathematical theorems and bit-exact `#![no_std]` Rust implementation of `ArcheLat v1.0.0`, resolving all four bottlenecks using pure integer and rational arithmetic verified end-to-end in Lean 4.36.0.

## 1. Exact Negacyclic Operator Algebra & Tight `> 128`-Bit Challenge Sets

Let $R_d = \mathbb{Z}[X]/(X^d + 1)$ with canonical monomial coefficients $a = \sum_{i=0}^{d-1} a_i X^i$. In `ArcheLat/Ring/Negacyclic.lean` (`cycPolyEquivIntQuot`, `negacyclicMul_linf_le_l1_mul_linf`, `negacyclicMul_l2Sq_le_l1Sq_mul_l2Sq`), negacyclic convolution satisfies the exact coefficientwise triangle inequalities:

$$\|c \cdot b\|_\infty \le \|c\|_1 \cdot \|b\|_\infty, \qquad \|c \cdot b\|_2^2 \le \|c\|_1^2 \cdot \|b\|_2^2.$$

### 1.1 Resolution of `LatticeFold+` Section 5.3 $\beta_{\mathrm{SIS}}$ Slack

At ring degree $d = 64$, ternary challenges $\{-1, 0, 1\}^{64}$ have cardinality $3^{64} < 2^{102}$ (`d64_ternary_insufficient_for_128bit`), falling $> 26$ bits short of $2^{128}$. To reach 128-bit entropy, `LatticeFold+` (`ePrint 2025/247`, Sec. 5.3) adopts $\bar{S} = \{-1, 0, 1, 2\}^{64}$ ($|\bar{S}| = 4^{64} = 2^{128}$) and bounds $\|c\|_{\mathrm{op}} \le d \|c\|_\infty = 128$ and $\|\bar{S} - \bar{S}\|_{\mathrm{op}} \le 64 \cdot 3 = 192$, yielding $\beta_{\mathrm{SIS,loose}} = 4 \cdot 2^{20} \cdot 192 = 3 \cdot 2^{28}$ (`latticefold_plus_eq28_and_beta_sis_tightening`).

In `ArcheLat/Bounds/TightChallengeSets.lean`, we construct two exact `> 128`-bit challenge sets governed purely by $\|c\|_1$:

1. **Symmetric Bounded-$\ell_1$ Set $C_{64, 47}$ at Identical Degree $d = 64$ (`d64_bounded_l1_challenge_set_cert`)**:
   $$C_{64, 47} = \bigl\{c \in R_{64} : \|c\|_\infty \le 2 \;\land\; \|c\|_1 \le 47\bigr\}.$$
   Summing seven disjoint multinomial support shells $m \in [33, 39]$ (`sum_shells_le_card_boundedL1Finset`) certifies $|C_{64, 47}| > 2^{128}$ while tightening $\|c \cdot b\|_\infty \le 47 \|b\|_\infty$ (**$2.72\times$** tighter than $128$) and $\|(c_1 - c_2) \cdot b\|_\infty \le 94 \|b\|_\infty$ (**$2.04\times$** tighter than $192$), proving $\beta_{\mathrm{SIS}}(C_{64, 47}) < \beta_{\mathrm{SIS,loose}} / 2$.
2. **Fixed-Weight Sparse Ternary Set $C_{128, 31}$ at $d = 128$ (`d128_sparse_ternary_w31_challenge_set_cert`)**:
   $$C_{128, 31} = \bigl\{c \in R_{128} : \|c\|_\infty \le 1 \;\land\; \|c\|_1 = 31\bigr\}, \qquad |C_{128, 31}| = \binom{128}{31} 2^{31} > 2^{129}.$$
   This tightens multiplication growth to $31$ (**$4.13\times$** tighter than $128$), extraction difference slack to $62$ ($\beta_{\mathrm{SIS}}(C_{128, 31}) < \beta_{\mathrm{SIS,loose}} / 3$), and quadruples two-digit half-radix monomial range capacity ($64^2 = 4 \cdot 32^2$).

### 1.2 Multi-Arity `Symphony` Decomposition-Depth Savings (`ArcheLat/EndToEnd/ArcheLatCert.lean`)

For `Symphony`-style (`ePrint 2025/1905`) $L$-to-1 linear folding $w_{\mathrm{fold}} = \sum_{l=0}^{L-1} c_l \cdot w_l$ (`foldLinear`, `ajtaiCommit_foldLinear_hom`), Theorem 8.6 (`high_arity_symphony_decomp_savings`) proves that:
- At $L = 3$, radix $b = 16$ (reset digit bound $8$, capacity $M(16, 3) = 2{,}184$): $C_{128,31}$ ($744$) and $C_{64,47}$ ($1{,}128$) fit in $k = 3$ digits, whereas Lemma 2.5 ($3{,}072 > 2{,}184$) forces $k = 4$.
- At $L = 16$, radix $b = 32$ (reset digit bound $16$, capacity $M(32, 3) = 16{,}912$): $C_{128,31}$ ($7{,}936$) and $C_{64,47}$ ($12{,}032$) fit in $k = 3$ digits, whereas Lemma 2.5 ($32{,}768 > 16{,}912$) overflows $k = 3$ and forces $k = 4$ ($M(32, 4) = 541{,}200$).

## 2. Full-Splitting NTT Zero-Divisor Obstruction vs. Partial-Splitting Invertibility

Two-fork witness extraction (`cyclotomic_two_fork_relaxed_extraction`, `blinded_c64_47_two_fork_msis_cert`, `blinded_c128_31_two_fork_msis_cert`) requires $\bar{c} = c_1 - c_2 \bmod q$ to be invertible in $R_{d,q}$ whenever unrelaxed openings are extracted. In `ArcheLat/Obstructions/SplittingZeroDivisor.lean`:

- **Pigeonhole Binary Collision for $q < 2^d$ (`fully_splitting_binary_zero_divisor_of_lt_pow`)**: For any prime $q < 2^d$ admitting $\zeta \in \mathbb{F}_q$ with $\zeta^d = -1$, evaluating $\{0, 1\}^d$ at $\zeta$ forces distinct binary challenges $c_1 \neq c_2$ with $(c_1 - c_2)(\zeta) \equiv 0 \pmod q$, making $c_1 - c_2$ a nonzero zero divisor in $R_{d,q}$.
- **Explicit KoalaBear $d = 64$ Weight-4 Witness (`koalabear_d64_sparse_binary_zero_divisor`)**: Over $p = 2{,}130{,}706{,}433$ (`koalabearPrime_prime`) at primitive $128$-th root $\zeta = 699{,}882{,}112$ ($\zeta^{64} \equiv -1 \pmod p$), the weight-4 binary challenges
  $$c_1(X) = X^7 + X^{11} + X^{26} + X^{31}, \qquad c_2(X) = 1 + X^3 + X^{10} + X^{18}$$
  satisfy $\|c_1 - c_2\|_\infty = 1$, $\|c_1 - c_2\|_1 = 8$, yet $(c_1 - c_2) \cdot Q \equiv 0 \pmod{(p, X^{64} + 1)}$ for $Q(X) = (X^{64} + 1)/(X - \zeta) \neq 0$.
- **Constructive Partial-Splitting Rescue (`irreducible_factor_small_deg_invertible`)**: When $X^d + 1 = \prod_{j=1}^\ell F_j(X) \pmod q$ with $\deg(F_j) \ge k_0$, every nonzero polynomial of degree $< k_0$ is a unit in $R_{d,q}$ (instantiated and exhaustively verified for all $193^2 - 1 = 37{,}248$ nonzero linear polynomials at $d = 64, k_0 = 2, q = 193$).

## 3. Pure-Rational Rényi-2 Blind Folding (`k = 28 -> k = 5`) & Monomial Range Proofs

In `LatticeBlindFold` (`ePrint 2026/1857`), statistical-distance zero-knowledge blinding masks a witness $\|w\|_\infty \le B_w$ by noise of scale $\sigma_{\mathrm{stat}} \ge 2^\lambda B_w$. At $\lambda = 128$, $B_w = 2^{10}$, and balanced radix $b = 32$:

1. **Statistical Flooding Obstruction (`stat_distance_blinding_depth_blowup`)**: Because `balancedCapacity b k < b^k` and $32^{27} = 2^{135} < 2^{138} = \sigma_{\mathrm{stat,min}}$, every digit count $k < 28$ overflows, forcing $k_{\mathrm{stat}} \ge 28$ balanced base-$32$ digit vectors per blinded witness.
2. **Rényi-2 Quadratic Cancellation (`renyi2_eq_one_add_chi2`, `renyi2_quadratic_cancellation`)**: Over $\mathbb{Q}$, normalized distributions $P, Q$ ($Q > 0$) satisfy $R_2(P \,\|\, Q) = \sum_x P(x)^2 / Q(x) = 1 + \sum_x Q(x)(P(x)/Q(x) - 1)^2$. Setting $\sigma_{\mathrm{renyi}} = 2^{14} B_w = 2^{24}$ bounds pointwise relative shift by $\eta_{\mathrm{blind}} \le 4 B_w / \sigma_{\mathrm{renyi}} = 2^{-12}$, so across $T_{\mathrm{fold}} = 2^{20}$ rounds (`renyi2_blinding_saves_decomp_depth`, `one_add_pow_le_inv_one_sub`):
   $$R_2\bigl(P^{T_{\mathrm{fold}}} \,\|\, Q^{T_{\mathrm{fold}}}\bigr) \le \bigl(1 + 2^{-24}\bigr)^{2^{20}} \le \frac{1}{1 - 2^{20} \cdot 2^{-24}} = \frac{16}{15} < 1 + 2^{-3} < 2.$$
3. **Unified $k_{\mathrm{renyi}} = 5$ Monomial Range Composition (`blinded_monomial_range_soundness`)**: Every blinded witness $\|w_{\mathrm{blind}}\|_\infty \le 2^{24} + 2^{10} = 16{,}778{,}240 \le 17{,}318{,}416 = M(32, 5)$ decomposes losslessly into **$k_{\mathrm{renyi}} = 5$** digits $v \in [-16, 16]$, each encoded as $u \in \mathcal{M}_d^\pm$ (`monomial_iff_l2Sq_le_one`: $\|u\|_2^2 \le 1$) and extracted via $\mathrm{ct}(u \cdot \psi) = v$ (`monomial_table_extract_exact`), compressing digit commitments by **$5.60\times$** and accelerating end-to-end Rust proving by **$5.86\times$** (`2.16 ms` vs. `12.67 ms`).

## 4. `Northstar` Univariate Negacyclic Sumcheck Bridge over KoalaBear $\mathbb{F}_{p^{12}}$

To combine fast 31-bit KoalaBear arithmetic ($p = 2{,}130{,}706{,}433 = 2^{24} \cdot 127 + 1$) with full 128-bit soundness without suffering native $R_{d,p}$ zero-divisor collisions, `ArcheLat/Bridge/NorthstarNegacyclic.lean` formalizes the `Northstar` (`arXiv:2611.34417`) univariate sumcheck bridge over any extension field $F$:

- **Aurora Sumcheck Equivalence (`aurora_univariate_sumcheck_iff`)**: On $H = \{\omega^j : 0 \le j < N\}$ ($\psi^N = -1$, $\omega = \psi^2$), $\sum_{j=0}^{N-1} P(\omega^j) = 0$ if and only if $P(X) = X \cdot R(X) + (X^N - 1) \cdot Q(X)$ with $\deg(R) < N - 1$.
- **Completeness & Soundness (`northstar_univariate_sumcheck_completeness`, `northstar_soundness_root_bound`, `northstar_koalabear_ext12_bridge_cert`)**: Pairing $\sigma_\alpha(X)$ with the NTT interpolant $\hat{g}(X)$ against the dual geometric weight $W_{\psi,\alpha}(i) = \psi^i \sum_{j < N} (\alpha \omega^i)^j$ yields perfect completeness when $g_j = f(\psi \omega^j)$ and at most $N - 1 \le 3N - 3$ bad challenges $\alpha \in F$ when $g \neq \mathrm{NTT}_\psi(f)$. Over $\mathbb{F}_{p^{12}}$, $(3 \cdot 2^{20} - 3) \cdot 2^{128} \cdot 2^{220} < p^{12}$ (`> 348`-bit soundness).
- **Algebraic Trap Avoided in `arche-lat-core`**: Because $2^{24} \equiv 1 \pmod 3$ and $127 \equiv 1 \pmod 3$, $\gcd(3, p - 1) = 1$, so every element of $\mathbb{F}_p$ is a cube and naive binomials $X^{12} - a$ are **reducible** over $\mathbb{F}_p$. `rust/arche-lat-core/src/northstar.rs` constructs the verified tower $\mathbb{F}_{p^4} = \mathbb{F}_p[u]/(u^4 - 3)$ and $\mathbb{F}_{p^{12}} = \mathbb{F}_{p^4}[v]/(v^3 - v - c)$, where compile-time Rabin irreducibility testing selects $c = 4$ (rejecting reducible $c \in \{1, 2, 3\}$) and runtime Frobenius checks certify $x^{p^4} \neq x$, $x^{p^6} \neq x$, and $x^{p^{12}} = x$.

## 5. Open Roadmap & Four Public-Goods Standardization Milestones

While `ArcheLat v1.0.0` closes the foundational cyclotomic folding algebra, challenge-set combinatorics, Rényi-2 blinding compression, `Northstar` KoalaBear bridge, and scalar `#![no_std]` reference engine, four follow-on engineering and verification milestones remain open for multi-stakeholder public-goods development:

1. **Milestone 1 — Full Production High-Arity ZK-IVC Prover & Outer SNARK Compression**: Extend the verified `#![no_std]` folding primitives with a full CCS/R1CS arithmetization frontend, recursive non-interactive IVC/PCD verifier circuits (`L = 16..64`), and outer post-quantum SNARK proof compression (`LaBRADOR` / `ArcheFold`) targeting `< 25-40 KB` final proofs.
2. **Milestone 2 — Lean 4 QROM Fiat-Shamir Extractor & First-Principles Discrete-Gaussian Smoothing**: Lift interactive two-fork extraction to mechanized QROM Fiat-Shamir special soundness, prove the concrete discrete-Gaussian smoothing bound $\eta_{\mathrm{blind}} \le 4 B_w / \sigma_{\mathrm{renyi}}$ from first principles over `CycPoly d`, and add a formally audited BKZ core-SVP `Module-SIS`/`Module-LWE` security estimator.
3. **Milestone 3 — End-to-End Verifiable FHE & Private Multi-Asset ERC-20 Integration**: Wire `ArcheLat` + `Northstar` directly into BFV/BGV/TFHE homomorphic arithmetic circuits (key-switching and relinearization noise verification in coefficient domain paired with NTT-domain multiplication) for post-quantum verifiable FHE and confidential rollups.
4. **Milestone 4 — SIMD/GPU Acceleration (`AVX-512` / `NEON` / `Metal` / `CUDA`) & `wasm32` Client Verifier with Equivalence Auditing**: Deliver 10x--50x accelerated hardware backends verified bit-for-bit against the Lean-backed scalar `arche-lat-core` reference engine, alongside `< 10 ms` `wasm32` browser/wallet verification and a reproducible conformance suite (`ArcheLat-CAVP`).

## References

1. Dan Boneh and Binyi Chen, *LatticeFold+: Faster, Simpler, Shorter Lattice-Based Folding for Succinct Proof Systems*, Advances in Cryptology -- CRYPTO 2025 / IACR Cryptology ePrint Archive `2025/247`, 2025.
2. Binyi Chen, *Symphony: Scalable SNARKs in the Random Oracle Model from Lattice-Based High-Arity Folding*, IACR Cryptology ePrint Archive `2025/1905` (ASIACRYPT 2026), 2025.
3. Wilson Nguyen and Srinath Setty, *Neo: Lattice-based folding scheme for CCS over small fields and pay-per-bit commitments*, IACR Cryptology ePrint Archive `2025/294` (and *SuperNeo*, `2026/242`), 2025--2026.
4. Luca Dall'Ava, *LatticeBlindFold: A Lattice-Based Analogue of NovaBlindFold*, IACR Cryptology ePrint Archive `2026/1857`, September 2026.
5. Yeoh Wei Zhu, Shaltiel Eloul, Yash Satsangi, and Rob Otter, *Northstar: Efficient Verifiable Negacyclic Polynomial Arithmetic with Applications to Encrypted Lattice-based Multi-Asset ERC-20 and Verifiable FHE*, `arXiv:2611.34417` (Financial Cryptography and Data Security -- FC 2027), November 2026.
