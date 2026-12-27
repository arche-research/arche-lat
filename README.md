# ArcheLat: Machine-Verified Cyclotomic Lattice Folding

**Splitting Obstructions, Tight Spectral Challenge Sets, Unconditional Discrete Rényi-2 Blind Folding, and Negacyclic Coefficient–NTT Bridges**

> Machine-verified Lean 4.36.0 formalization (`165/165` audited public theorems out of `355` public `theorem` declarations; `464` line-start public `theorem+lemma` declarations and `649` total including private proofs, plus `18` inline `@[simp] lemma` helpers = `482 / 667` overall across `15` `.lean` files, `21,275` net LOC, anchored by `28` pure-`Init` zero-import `[]` zero-axiom audited theorems out of `201` public `theorem` declarations across `4` standalone bare-kernel modules totaling `6,423` LOC) and zero-dependency `#![no_std]`, `#![forbid(unsafe_code)]` Rust engine (`9,287` net `.rs` LOC = `5,606` `src/` + `3,681` `tests/`, **`9` test functions across `2` test suites** [`8` in `parity_and_bench.rs` + `1` in `ville_ct_gate.rs`], verified under ARM64 `--emit=asm` disassembly with `9/9` prover kernels at `0` forward conditional branches and `16`-arm `Q80.48` Ville constant-time e-processes across `8/8` negative timing harnesses plus `1/1` positive sabotage control) establishing cyclotomic full-splitting zero-divisor obstructions, degree-`8` partial-splitting irreducibility (`q ≡ 17 mod 32`), `[LS18]` short-difference invertibility, and unconditional unit invertibility on `C₆₄,₄₇` for Lucas-certified primes (`Q48`/`Q50`/`Q60`), `> 128`-bit tight challenge sets (`C₆₄,₄₇` / `C₆₄,₄₇ˢᵖᵉᶜ` / `C₁₂₈,₃₁`) with pure-kernel DP/`SampleInBall` uniformity and zero-axiom Gershgorin spectral certificates, arity-independent coordinate-wise `(L + 1)`-fork extraction, unconditional discrete-PMF search-game witness-hiding Rényi-2 blind folding (`k = 4` Terminal IVC / `6..7` Per-Round PCD at exact `m = d·n` scaling under two-fork `β_SIS = 80 B_{2,blind}` and 4-constant Core-SVP sensitivity, `< 2⁻³⁹⁹` discrete-product MGF concentration, `H = 6,039,797,760` adaptive Doob/Ville PCD optional stopping with stopped-tree Cauchy–Schwarz event transfer, hardware-exact `i128`/`u128`/single-subtraction `0 ≤ r < 2q` Barrett fixed-width certificates, and an `8/8`-gate fail-closed executable folding verifier), and an adaptive two-round kernel-inhabited Rabin-certified KoalaBear F<sub>p<sup>12</sup></sub> univariate negacyclic sumcheck bridge.

- **Version:** `v1.2.0` (Revised Release: `2026-12-26`; Initial Public Release: `2026-12-17`; clean-room pure-integer/pure-rational specification & constant-time witness engine)

- **Founder & Chief Scientist:** Stella Tingjin Dong (Arche Research · Universal Axioms, Formal Verification & Machine-Verified Systems · ORCID: `0009-0003-0636-4761`)
- **Website & Commercial Inquiries:** [arche-research.org](https://arche-research.org) · [Enterprise Licensing, Custom Audits & PQ Migration](https://arche-research.org/#engage) · [`enterprise@arche-research.org`](mailto:enterprise@arche-research.org) · Grants: [`grants@arche-research.org`](mailto:grants@arche-research.org)
- **Toolchain:** Lean `v4.36.0` + Mathlib `v4.36.0` (`21,275` net LOC across `15` `.lean` files, `165/165` foundationally audited public theorems out of `355` public `theorem` declarations [`464` line-start public / `649` total `theorem+lemma` declarations, plus `18` inline `@[simp] lemma` helpers = `482 / 667` overall], incl. `28` pure-`Init` `[]` zero-axiom audited / `201` public `theorem` declarations + `2` `[propext, Quot.sound]` + `135` `[propext, Classical.choice, Quot.sound]`) & Rust `edition = "2021"` (`9,287` net `.rs` LOC across `5,606` `src/` + `3,681` `tests/`, `9` test functions across `2` test suites, `#![no_std]`, `#![forbid(unsafe_code)]`, zero crate dependencies, zero IEEE-754 arithmetic, `8/8` reachable `VerifyError` gates, 64-bit KoalaBear & single-subtraction `0 ≤ r < 2q` 128-bit/192-bit division-free Barrett reduction, `9/9` ARM64 prover kernels with `0` forward conditional branches, `8/8 + 1` Ville `Q80.48` CT timing gates) + `1,756` net LOC across two zero-float Python SSOT/CT verifiers (`0`-byte diff vs. `GoldenEmit.lean`, exact `Fraction` Chen–Nguyen Core-SVP cross-check, `7/7` 1-Hot guard sabotages)
- **License:** Dual-licensed under `Apache-2.0 OR MIT` ([`LICENSE-APACHE`](LICENSE-APACHE), [`LICENSE-MIT`](LICENSE-MIT))
- **Archival DOIs:** Software Concept DOI `10.5281/zenodo.25324726` · Reserved Preprint DOI `10.5281/zenodo.25626189`
- **Technical Specification:** [`docs/ARCHELAT_TECHNICAL_NOTE.md`](docs/ARCHELAT_TECHNICAL_NOTE.md)

### Headline Impact (`Literature Baseline → ArcheLat v1.2.0`)

| Metric | Prior Literature Baseline | **`ArcheLat v1.2.0`** | Structural Gain |
| :--- | :--- | :--- | :--- |
| **Blind Folding Depth, Dual Size (`B_digits / B_commit^(+2)`) & Latency** *(3-Way HVZK Trade-Off, `80 B₂`, 4-const Core-SVP)* | Witness-level `2⁻¹²⁸` flooding (`k=28`) **fails** on `Q48/Q60` (`144.85b/145.09b`); Digit-level Stat. HVZK (`k=28`, `28` checks): `52.50 KiB` digits / `56.25 KiB` total (both IVC & PCD); Rejection HVZK (`[Lyu12, Dal26]`): `33.75/47.25` (`63.34%` abort, `ℓ₂`) or `54.00/72.00 KiB` (`8.00%` abort, `ℓ∞`) | Unconditional discrete-PMF 4-fold Irwin–Hall Rényi-2 (`0%` abort): **`k = 4`** Terminal IVC (`κ=26, Q48, 133.97b Q`: **`39.00/58.50 KiB`**, **`73.72 ms`** scalar digit-check mode `vm=false`) · **`k = 6`** PCD (`κ=37, Q60, 132.49b Q`: **`104.06/138.75 KiB`**, **`171.83 ms`**) · **`k = 7`** PCD (`κ=38, 128.82b Q`: **`124.69/160.31 KiB`**, **`212.44 ms`**) | **Zero aborts + `k ∈ {4, 6, 7}`** (`< 2⁻³⁹⁹` `ℓ₂²` MGF tail; stopped-tree adaptive Cauchy–Schwarz event transfer; `lb=27` discrete `R₂ > 2.85 > 2` [env. `> 4`] rejected) |
| **Challenge Operator & β<sub>SIS</sub> Slack** (*LatticeFold+*) | Naive Lemma 2.5 `128` op / `192` diff (`3⁶⁴ < 2¹⁰²` ternary deficit) | **`C₆₄,₄₇`** (`47`/`94`) · **`C₆₄,₄₇ˢᵖᵉᶜ`** (`‖c‖₂,op ≤ 20`; `908,828 / 10⁶` = `90.88%`, `99.9999%` CP `≥ 128.03b`) · **`C₁₂₈,₃₁`** (`31`/`62`) | **`2.72×–4.13×` tighter `ℓ∞` op · `6.4×` tighter spectral `ℓ₂` op** + kernel-verified DP/`SampleInBall` bijections |
| **High-Arity Folding & Extraction** (*Symphony*, `L=16, b=32`) | Lemma 2.5 overflows `k = 3` → **`k = 4`**; naive textbook `L`-fork Vandermonde explodes as `47¹⁵` | **`k = 3`** (`164.74b Q`, `Q50`, `β_SIS = 144,769,024`: **`4.69 ms` prove / `7.01 ms` verify**) + coordinate-wise `(L + 1)`-fork | **`-25%` Ajtai digit commitments + arity-independent `≤ 94` extraction slack** |
| **Splitting Primes, *Northstar* Bridge & Bare-Kernel / CT Assurance** | `q < 2^d` full-splitting zero divisors · naive reducible `X¹² − 3` on KoalaBear · unverified `i128` overflow (`a₀ = 2⁶⁴`) | Degree-`8` irred. (`q ≡ 17 mod 32`) + unconditional `Q48/Q50/Q60` `IsUnit` · inhabited `KoalaBearFp12` (`92 μs–6.98 ms`) · `4` bare-kernel Lean modules (`28` `[]`) + ARM64 ASM & Ville CT | **`> 348b` adaptive 2-round margin · `8/8` `VerifyError` gates · `9/9` ASM kernels `0` fwd-br · `8/8 + 1` Ville CT · `27/27` probes · `7/7` 1-Hot sabotages** |

## Orthogonal Verification Topology & Crypto-Agility (`Arche` Series I)

`ArcheLat` is **`Series I · 02`** of [`Arche`](https://github.com/arche-research) (**`58,198` total Lean 4.36.0 net LOC** across `44` `.lean` files, **`645/645` audited public / `1,842` total theorems and lemmas** [`112` pure-`Init` `[]` zero-axiom] verified strictly over subsets of `{propext, Classical.choice, Quot.sound}` + **`27,096` `#![no_std]` Rust net `.rs` LOC** + **`7,413` zero-float Python net LOC** across `9` verifiers — zero `sorry`, zero `Float`/`Real`, zero `native_decide`):

<p align="center">
  <a href="https://arche-research.org/#trilogy">
    <img src="https://raw.githubusercontent.com/arche-research/.github/main/assets/arche-trilogy-architecture.svg" alt="Arche Series I Orthogonal Verification Topology and Heterogeneous Crypto-Agility" width="100%" />
  </a>
</p>

| ID | Project | Orthogonal Domain | Mathematical Foundation & Cross-Artifact Bridge |
| :--- | :--- | :--- | :--- |
| **`I-01`** | [`ArcheFold`](https://github.com/arche-research/arche-fold) (`v1.3.0`) | Information-Theoretic Code-Based IOPP (`Folded-RS`) | KoalaBear F<sub>p<sup>12</sup></sub> Folded-RS contiguous-arc MCA & unsheared GS dichotomy (`14,418` Lean LOC across `14` files, `136/136` audited [`21` pure `[]`], `5,284` Rust LOC, `2,255` Python LOC; Preprint DOI `10.5281/zenodo.25626151`; ↔ bridged to `I-02` via `Northstar`) |
| **`I-02`** | **[`ArcheLat`](https://github.com/arche-research/arche-lat)** *(this repo, `v1.2.0`)* | **Cyclotomic Lattice Folding & Verifiable FHE** | Cyclotomic R<sub>q</sub> = ℤ<sub>q</sub>[X]/(X<sup>d</sup>+1), deg-`8` irred. + unconditional `Q48/Q50/Q60` `IsUnit`, tight spectral challenges (`C₆₄,₄₇ˢᵖᵉᶜ`, `C₁₂₈,₃₁`), coordinate-wise `(L + 1)`-fork, unconditional discrete-PMF Rényi-2 blinding (`39.00/58.50`, `104.06/138.75`, `124.69/160.31 KiB`) with `< 2⁻³⁹⁹` MGF, `H = 6.04 × 10⁹` adaptive Doob/Ville + stopped-tree event transfer, `4` bare-kernel `[]` modules (`6,423` LOC), & `Northstar` `KoalaBearFp12` bridge (**`21,275` Lean LOC across `15` files, `165/165` audited / `355` public `theorem` [`464` public / `649` total `theorem+lemma`] incl. `28` `[]` zero-axiom, `9,287` Rust LOC, `1,756` Python LOC**; Preprint DOI `10.5281/zenodo.25626189`) |
| **`I-03`** | [`ArcheFN`](https://github.com/arche-research/arche-fn) (`v1.2.0`) | Draft NIST FIPS 206 Zero-Float Signatures (`FN-DSA`) | Zero-float `Q64.64` NTRU fixed-point signing & pure-ℚ Rényi-2/256/512 calculus (`22,505` Lean LOC across `15` files, `344/344` audited [`63` pure `[]`], `12,525` Rust LOC, `3,402` Python LOC; Preprint DOI `10.5281/zenodo.25626219`; ↔ shares pure-ℚ Rényi-2 kernel with `I-02`) |

> **Architecture Note — Homologous Verification Kernel, Heterogeneous Crypto-Agility:** All three Series I artifacts share one Lean 4.36.0 bare-kernel verification substrate (`112` pure-`Init` `[]` theorems) while decoupling hardness assumptions. In the **Nominal Performance Regime** (`Lattice + Code-Based IOPP`), `ArcheFN` + `ArcheLat` + `ArcheFold` maximize bandwidth and latency efficiency across the shared KoalaBear F<sub>p<sup>12</sup></sub> `Northstar` bridge. In a **Minimal-Assumption Regime** (`Lattice-Free: Code + Hash`), because **`ArcheFold` itself is information-theoretically sound—assuming neither lattices nor hashes in its core proof** (symmetric hashing enters only via Merkle/Fiat–Shamir SNARK compilation)—systems can decouple `ArcheLat` and `ArcheFN` while retaining the same Lean 4 trust base and pairing `ArcheFold` with stateless hash-based signatures (NIST FIPS 205 / SLH-DSA).

## Overview

`ArcheLat` is a clean-room, pure-integer and pure-rational (`ℕ`, `ℤ`, `ℚ`, `ZMod`, `Polynomial`, and `Field` only, with zero IEEE-754 approximations and zero unproved obligations) Lean 4.36.0 formalization and executable `#![no_std]` Rust reference engine (`rust/arche-lat-core`) for power-of-two cyclotomic lattice folding over `R_d = ℤ[X]/(X^d + 1)` and `R_{d,q} = (ℤ/qℤ)[X]/(X^d + 1)`.

### Five Cryptographic & Verification Advances in `ArcheLat v1.2.0`

1. **Full-Splitting NTT Zero-Divisor Obstruction, Degree-8 Partial-Splitting Irreducibility (`q ≡ 17 mod 32`) & Unconditional `Q48`/`Q50`/`Q60` Unit Certificates**
   `ArcheLat/Obstructions/SplittingZeroDivisor.lean` generalizes full-splitting zero-divisor obstructions to arbitrary composite or prime moduli `1 < q` (`fully_splitting_short_zero_divisor`, `fully_splitting_binary_zero_divisor_of_lt_pow`), exhibits an explicit weight-4 binary collision over KoalaBear `p = 2,130,706,433` at `d = 64` (`‖c₁ - c₂‖₁ = 8`, `koalabear_d64_sparse_binary_zero_divisor`), certifies all `193² - 1 = 37,248` linear units of `CycMod 64 193` (`partial_splitting_d64_q193_linear_unit_card`), proves degree-`8` binomial irreducibility `Irreducible (X^8 - ζ)` and `X^64 + 1` splitting into eight irreducible degree-`8` factors whenever `q % 32 = 17` (`irreducible_X_pow_eight_sub_C_of_mod32_eq_17`, `exists_deg8_irreducible_splitting_X64_add_one`), and combines shifted Eisenstein irreducibility (`irreducible_X_pow_two_pow_add_one_int`) with a pure-`ℚ` Schur-complement Fischer–Hadamard determinant inequality (`hadamard_det_sq_le_prod_col_l2`) to discharge the **Lyubashevsky–Seiler `[LS18]` short-difference invertibility theorem** (`ls18_partial_splitting_short_diff_invertible`) and **unconditional `IsUnit` invertibility on `C₆₄,₄₇`** for Lucas-proved production primes `Q48 = 2⁴⁸ - 527`, `Q50 = 2⁵⁰ - 591`, and `Q60 = 2⁶⁰ - 399` (`partial_split_q48_isUnit`, `partial_split_q50_isUnit`, `partial_split_q60_isUnit`).

2. **Tight `> 128`-Bit Spectral Challenge Sets (`C₆₄,₄₇`, `C₆₄,₄₇ˢᵖᵉᶜ` & `C₁₂₈,₃₁`), Kernel-Verified Bijections & Arity-Independent `(L + 1)`-Fork Extraction**
   `ArcheLat/Bounds/TightChallengeSets.lean` proves (`d64_ternary_insufficient_for_128bit`) why ternary challenges `{-1, 0, 1}⁶⁴` fall `> 26` bits short of 128-bit entropy (`3⁶⁴ < 2¹⁰²`), and combines `‖c · b‖∞ ≤ ‖c‖₁ · ‖b‖∞` with the pure-`ℤ` iterated Gelfand bound (`negacyclicMul_l2NormSq_pow_le_iterConjSq`) to certify:
   - **`C₆₄,₄₇` & `C₆₄,₄₇ˢᵖᵉᶜ`** (`c64_47_exact_cardinality`, `d64_bounded_l1_challenge_set_cert`, `c64_47_spec_operator_bound`, `c64_47_unrank_rank_bijection`): `{c ∈ R₆₄ : ‖c‖∞ ≤ 2 ∧ ‖c‖₁ ≤ 47}` has exact 39-digit cardinality `383,160,625,793,024,273,005,785,178,638,513,741,569 > 2¹²⁸`, cuts `ℓ∞` growth by **`2.72×`** (`128 → 47`) and difference slack by **`2.04×`** (`192 → 94`), admits an order-2 Gelfand spectral subset `C₆₄,₄₇ˢᵖᵉᶜ` certifying `‖c · w‖₂ ≤ 20 ‖w‖₂` (`c64_47_spec_operator_bound`), with deterministic `10⁶`-sample `SHAKE256` acceptance `908,828 / 1,000,000` (`90.8828%`, `1.10` mean draws) and `99.9999%` Clopper–Pearson lower bound `p_low = 90.7453% > 88.8093%` (`≥ 128.0311 bits`), and is sampled via a kernel-verified `65 × 48` lexicographic DP rank/unrank bijection (`48.0 KiB` default or `768-B` streaming `--features compact-dp`).
   - **`C₁₂₈,₃₁`** (`d128_sparse_ternary_w31_challenge_set_cert`, `c128_31_sampleInBall_uniform_cert`): `{c ∈ R₁₂₈ : ‖c‖∞ ≤ 1 ∧ ‖c‖₁ = 31}` achieves `|C₁₂₈,₃₁| = C(128, 31) · 2³¹ > 2¹²⁹`, cuts growth by **`4.13×`** (`128 → 31`), and is sampled with mechanized exact `31!`-fiber uniformity via 7-bit masked `SampleInBall`.
   - **High-Arity `Symphony` `k = 3` Compression & Coordinate-Wise `(L + 1)`-Fork Extraction** (`ivc_d64_b32_k3_symphony_steady_state`, `coordinatewise_multi_arity_two_fork_extraction`, `symphony_l16_c64_47_coord_fork_msis_cert`): Compresses `Symphony` `L = 16` depth from `k = 4` to **`k = 3`** (`12,032 ≤ 16,912`, `4.69 ms` prove / `7.01 ms` verify at `164.74b Q`, exact `β_SIS = √4096 · 2 · 47 · (2 · 12,032) = 144,769,024`) while keeping `(L + 1)`-fork extraction slack arity-independent (`≤ 94`, avoiding `47^(L-1)` textbook Vandermonde blowup).

3. **Unconditional Discrete-PMF Rényi-2 Blind Folding (`k = 4 / 6 / 7`), `< 2⁻³⁹⁹` MGF Tail & `H = 6.04 × 10⁹` Adaptive Stopped-Tree Transfer**
   `ArcheLat/Folding/BlindFoldRenyi.lean` proves (`stat_distance_blinding_depth_blowup`) that witness-level `2⁻¹²⁸` statistical flooding (`σ_stat ≥ 2¹³⁸` at `B_w = 2¹⁰`) requires `k_stat ≥ 28` and fails to fit inside `Q48`/`Q60` (`144.85b`/`145.09b`). Using the zero-rejection split-limb 4-fold Irwin–Hall law (`splitIrwinHall4_discrete_pmf_renyi2_bridge`, `truncTriCore_discrete_renyi2_cert`), `ArcheLat` proves **unconditionally over the exact discrete piecewise-cubic PMF** that `R₂(w + R_L ‖ Q_{L₁,L₂}) = 1 + χ²_disc ≤ 1 + 4 B_w² / L² = 1 + (4 B_w / σ)²` (`64 B_w ≤ L`), proves an exact **`< 2⁻³⁹⁹` discrete-product-PMF `ℓ₂²`-gate concentration bound** (`irwin_hall4_l2_gate_concentration_cert`), generalizes blinded monomial range soundness across `k ∈ {4, 5, 6, 7}` (`blinded_monomial_range_soundness_gen`, `blinded_monomial_range_soundness_k4_k5_k6_k7_cert`), and proves exact stopped-tree Cauchy–Schwarz event transfer (`adaptive_stopped_tree_renyi2_event_transfer`) across the full `H = 5,760 · 2²⁰ = 6,039,797,760` coordinate-round horizon (`adaptive_splitIrwinHall4_supermartingale_bridge`). Under two-fork `β_SIS = 80 B_{2,blind}` and 4-constant Core-SVP sensitivity (`0.292/0.265/0.257/0.2075 β`):
   - **Terminal IVC (`k = 4`)** (`renyi2_prod_ivc_m4096_k4_cert`, `archelat_v2_prod_ivc_m4096_k4_end_to_end_cert`): `κ = 26, m = 4,096, T = 1, lb = 18, σ = 2¹⁹, Q48`, `R₂ < 1.2840 < 2`, **`133.97b Q`** (`150.68b Q` clamped at `0.257 β`), dual proof size **`39.00 / 58.50 KiB`**, warmed-up Apple M3 Max median **`73.72 ms`** prove (`vm=false`, IQR `11.77 ms`) / **`54.14 ms`** verify (`vm=false`, IQR `1.62 ms`).
   - **Per-Round PCD (`k = 6`)** (`renyi2_prod_pcd_m5760_k6_cert`, `archelat_v2_prod_pcd_m5760_k6_end_to_end_cert`): `κ = 37, m = 5,760, T = 2²⁰, lb = 28, σ = 2²⁹, Q60`, `R₂ < 1.4213 < 2`, **`132.49b Q`** (`141.48b Q` clamped), dual proof size **`104.06 / 138.75 KiB`**, warmed-up median **`171.83 ms`** prove (`vm=false`, IQR `6.47 ms`) / **`153.54 ms`** verify (`vm=false`, IQR `7.89 ms`).
   - **Conservative High-Margin PCD (`k = 7`, 6-part capstone) & Exact `lb = 27` Failure Witness** (`renyi2_prod_pcd_m5760_k7_cert`, `archelat_v2_prod_pcd_m5760_k7_end_to_end_cert`, `splitIrwinHall4_discrete_pmf_lb27_lower_bound`, `renyi2_prod_m5760_lb27_exceeds_two`): `κ = 38, lb = 29, σ = 2³⁰`, `R₂ < 1.0919`, **`128.82b Q`** (`137.82b Q` clamped), dual proof size **`124.69 / 160.31 KiB`**, warmed-up median **`212.44 ms`** prove / **`175.35 ms`** verify, while `lb = 27` provably breaks witness-hiding with true exact discrete-PMF `R₂ > 2.85 > 2` (exact numerical `≈ 3.69`; upper envelope `> 4.03 > 4`).

4. **`Northstar` Univariate Negacyclic Coefficient ↔ NTT Sumcheck Bridge over Inhabited `KoalaBearFp12` & 3-Prime CRT Lifting**
   `ArcheLat/Bridge/NorthstarNegacyclic.lean` formalizes the `Northstar` (`arXiv:2611.34417`, FC 2027) univariate sumcheck equivalence (`aurora_univariate_sumcheck_iff`, `northstar_univariate_sumcheck_completeness`, `northstar_two_round_soundness_bound` proving adaptive two-round soundness `≤ (3N - 3)/|F|`), exhibits the naive `X¹² - 3` factorization on KoalaBear (`c₀ = 2,042,456,021`, `koalabear_X12_sub_3_reducible`), constructs the inhabited extension tower `KoalaBearFp4 = F_p[u]/(u⁴ − 3)` and `KoalaBearFp12 = F_{p⁴}[v]/(v³ − v − 4)` directly inside Lean 4's kernel (`koalabear_u4_sub_3_irreducible`, `koalabear_v3_sub_v_sub_4_irreducible_over_fp4`, `koalabearFp12_univ_card_cert`, `koalabearPsi20_negacyclic_root_cert`, `northstar_koalabear_ext12_bridge_cert`), and certifies 3-prime CRT non-wraparound quotient-witness lifting uniqueness (`dual_modulus_crt_lifting_unique`).

5. **Four Zero-Import Bare-Kernel (`[]`) Lean 4.36.0 Modules, `0`-Byte `GoldenEmit` SSOT & ARM64 ASM + Ville CT Verification**
   Four standalone pure-`Init` (`Imports: []`, `[]` axioms, `6,423` net LOC, `28` audited / `201` public `theorem` declarations) modules certify adaptive Doob/Ville optional stopping and stopped-tree Cauchy–Schwarz event transfer (`AdaptiveTranscriptSupermartingale.lean`, `2,829` LOC, `13` `[]` audited / `78` public theorems), hardware-exact `i128`/`u128` (`a₀ = 2⁶⁴` wraparound escape) and single-subtraction `0 ≤ r < 2q ≤ 2⁶³` 4-prime 128b/192b Barrett arithmetic (`FixedWidthArithmeticCert.lean`, `1,519` LOC, `7` `[]` / `52` public theorems), an `8/8`-gate fail-closed challenge-bound executable folding verifier (`ExecutableFoldingVerifier.lean`, `1,393` LOC, `5` `[]` / `39` public theorems), and Gershgorin Gram PSD (`GershgorinSpectralCert.lean`, `682` LOC, `3` `[]` / `32` public theorems), paired with `GoldenEmit.lean` (`1,467`-byte SSOT JSON, `0`-byte drift vs. Rust & Python) and automated ARM64 `--emit=asm` + `16`-arm `Q80.48` Ville constant-time verification (`verify_ct_asm_and_ville_gate.py`).

## Repository Architecture

```text
arche-lat/
├── ArcheLat.lean                                      # Root Lean 4.36.0 umbrella module (19 LOC; excludes AxiomAudit)
├── ArcheLat/
│   ├── Ring/Negacyclic.lean                           # Z[X]/(X^d+1), CycMod, l_1/l_inf/l_2^2 & iterated Gelfand bounds (954 LOC)
│   ├── Ring/FixedWidthArithmeticCert.lean             # [Pure Init, [] axioms]: i128/u128 wraparound & 0<=r<2q 128b/192b Barrett (1,519 LOC)
│   ├── Obstructions/SplittingZeroDivisor.lean         # q<2^d ZDs, KoalaBear wt-4, deg-8 irred., [LS18] & Q48/Q50/Q60 IsUnit (1,913 LOC)
│   ├── RangeProof/MonomialTable.lean                  # Monomial constant-term extraction & balanced base-b reset (345 LOC)
│   ├── Folding/RelaxedExtraction.lean                 # Ajtai commit, IsUnit-free 2-fork, L-fork & coord-wise (L+1)-fork (787 LOC)
│   ├── Folding/BlindFoldRenyi.lean                    # Unconditional discrete-PMF Renyi-2, <2^-399 MGF & k=4/6/7/lb=27 certs (6,191 LOC)
│   ├── Folding/AdaptiveTranscriptSupermartingale.lean # [Pure Init, [] axioms]: Doob/Ville + stopped-tree event transfer (2,829 LOC)
│   ├── Bounds/TightChallengeSets.lean                 # C_{64,47}/C_{64,47}^spec/C_{128,31}, DP & SampleInBall bijections (1,286 LOC)
│   ├── Bounds/GershgorinSpectralCert.lean             # [Pure Init, [] axioms]: Zero-axiom Gershgorin negacyclic Gram PSD (682 LOC)
│   ├── Verifier/ExecutableFoldingVerifier.lean        # [Pure Init, [] axioms]: 8/8-gate challenge-bound verifier & MR64+q%32=17 (1,393 LOC)
│   ├── Bridge/NorthstarNegacyclic.lean                # Northstar 2-round sumcheck, inhabited KoalaBearFp12 & 3-prime CRT (1,215 LOC)
│   ├── EndToEnd/ArcheLatCert.lean                     # 80*B_{2,blind} MSIS, k=4..7 range, H=6.04e9 bridge & 6-part k=7 capstone (1,811 LOC)
│   ├── GoldenEmit.lean                                # Kernel-certified 1,467-byte SSOT JSON manifest emitter (105 LOC)
│   └── AxiomAudit.lean                                # Transitive #print axioms audit across all 165 flagship theorems (226 LOC)
├── rust/arche-lat-core/
│   ├── Cargo.toml                                     # Zero-dependency #![no_std] manifest (default / compact-dp, 15 LOC)
│   ├── src/
│   │   ├── lib.rs                                     # #![no_std] #![forbid(unsafe_code)] exports, scrubbers & SSOT constants (158 LOC)
│   │   ├── ring.rs                                    # 64b/128b/192b single-sub Barrett (0<=r<2q) & CT CycPoly/CycMod kernels (1,247 LOC)
│   │   ├── monomial.rs                                # Panic-free CT signed monomial check, ct(u * psi) & base-32 decomp (298 LOC)
│   │   ├── challenges.rs                              # FIPS 202 SHAKE256, 48 KiB / 768 B compact-dp C_{64,47}, Gelfand & SampleInBall (806 LOC)
│   │   ├── folding.rs                                 # Ajtai commit, L-arity fold, CT I192 k=4/6/7 vs k=28 & 8-gate VerifyError (1,765 LOC)
│   │   └── northstar.rs                               # Canonical Barrett Fp/Fp4/Fp12 Rabin tower & O(N log N) sumcheck engine (1,332 LOC)
│   └── tests/                                         # 9 test functions across 2 integration test suites (3,681 LOC)
│       ├── parity_and_bench.rs                        # 8 tests: 0-B SSOT, 27+ probes, forgery check, 10^6 C_{64,47}^spec & benches (2,879 LOC)
│       └── ville_ct_gate.rs                           # 1 test: 16-arm Q80.48 Ville CT e-process across 8 negative + 1 positive harnesses (802 LOC)
├── scripts/
│   ├── verify_parameter_frontier_and_guards.py        # Pure-Fraction Core-SVP, lb=27 disc LB, 10^6 CP floor, 0-B SSOT & 7/7 sabotages (1,329 LOC)
│   └── verify_ct_asm_and_ville_gate.py                # Automated ARM64 --emit=asm (9/9 kernels, 0 fwd-br) & 8/8+1 Ville CT gate (427 LOC)
├── docs/ARCHELAT_TECHNICAL_NOTE.md                    # Formal IACR ePrint-style cryptographic specification
├── CITATION.cff                                       # Citation File Format 1.2.0 metadata (v1.2.0)
├── LICENSE-APACHE                                     # Apache License 2.0
└── LICENSE-MIT                                        # MIT License
```

## All 165 Foundationally Audited Lean 4.36.0 Theorems

Every declaration below is a genuine public `theorem` audited in [`ArcheLat/AxiomAudit.lean`](ArcheLat/AxiomAudit.lean) (`165` flagship audited public theorems out of `355` public `theorem` declarations; `464` line-start public `theorem+lemma` declarations and `649` total including private proofs, plus `18` inline `@[simp] lemma` helpers = `482 / 667` overall across `15` `.lean` files, `21,275` net LOC) with exact transitive axiom stratification: **`28`** pure-`Init` zero-import `[]` zero-axiom audited theorems (`201` public `theorem` declarations across `6,423` LOC), **`2`** choice-free `[propext, Quot.sound]` theorems, and **`135`** `[propext, Classical.choice, Quot.sound]` theorems (zero `sorry`, zero `native_decide`, zero `Float`/`Real`).

| # | Module | Theorem | Formal Guarantee |
|---:|:---|:---|:---|
| 1 | `Ring.Negacyclic` | `CycPoly.negacyclicMul_coeff_eq_sum` | Closed-form signed negacyclic convolution formula |
| 2 | `Ring.Negacyclic` | `CycPoly.toIntQuotRingHom_bijective` | Ring isomorphism bijection `CycPoly d ≃+* ℤ[X] / (X^d + 1)` |
| 3 | `Ring.Negacyclic` | `CycPoly.negacyclicMul_linf_le_l1_mul_linf` | Sharp operator inequality `‖a * b‖_∞ ≤ ‖a‖_1 * ‖b‖_∞` |
| 4 | `Ring.Negacyclic` | `CycPoly.negacyclicMul_linf_le_dim_mul_linf` | Naive dimension bound `‖a * b‖_∞ ≤ d * ‖a‖_∞ * ‖b‖_∞` |
| 5 | `Ring.Negacyclic` | `CycPoly.negacyclicMul_l2Sq_le_l1Sq_mul_l2Sq` | Young Euclidean convolution bound `‖a * b‖_2^2 ≤ ‖a‖_1^2 * ‖b‖_2^2` |
| 6 | `Ring.Negacyclic` | `CycPoly.signedMonomial_mul_isometry` | Exact `l_∞`, `l_1`, `l_2^2` norm preservation by `±X^k` |
| 7 | `Ring.Negacyclic` | `CycPoly.negacyclicConj_negacyclicConj` | Pure `{propext, Quot.sound}` involution `conj(conj(a)) = a` |
| 8 | `Ring.Negacyclic` | `CycPoly.constCoeff_mul_negacyclicConj` | Universal dot-product identity `ct(a * conj(b)) = ∑ a_i b_i` |
| 9 | `Ring.Negacyclic` | `CycPoly.constCoeff_mul_negacyclicConj_eq_l2NormSq` | Quadratic constant-term identity `ct(a * conj(a)) = ‖a‖_2^2` |
| 10 | `Ring.Negacyclic` | `CycPoly.negacyclicConj_mul` | Multiplicative involution `conj(a * b) = conj(a) * conj(b)` |
| 11 | `Ring.Negacyclic` | `CycPoly.linfNorm_mul_negacyclicConj_le_l2NormSq` | Autocorrelation peak bound `‖b * conj(b)‖_∞ ≤ ‖b‖_2^2` |
| 12 | `Ring.Negacyclic` | `CycPoly.negacyclicMul_l2NormSq_pow_le_iterConjSq` | Pure-`ℤ` iterated Gelfand bound `‖a * b‖_2^(2^{r+1}) ≤ ‖(a * conj(a))^(2^r)‖_1 * ‖b‖_2^(2^{r+1})` |
| 13 | `Ring.Negacyclic` | `CycPoly.negacyclicMul_l2Sq_le_of_iterConjSq` | Spectral operator certificate `‖(a * conj(a))^(2^r)‖_1 ≤ B^(2·2^r) → ‖a * b‖_2^2 ≤ B^2 ‖b‖_2^2` |
| 14 | `Obstructions.SplittingZeroDivisor` | `CycMod.zmod_pow_eq_modPow` | Pure `{propext, Quot.sound}` binary modular exponentiation soundness |
| 15 | `Obstructions.SplittingZeroDivisor` | `CycMod.zero_divisor_of_evalAtRoot_eq_zero` | Vanishing at `ζ^d = -1` yields a nonzero zero divisor over any `1 < q` |
| 16 | `Obstructions.SplittingZeroDivisor` | `CycMod.fully_splitting_short_zero_divisor` | 2-sparse `X - ζ` is a nonzero non-unit in prime/composite fully-splitting `R_q` |
| 17 | `Obstructions.SplittingZeroDivisor` | `CycMod.modReduction_ne_zero_of_linfNorm_lt` | Nonzero `z` with `‖z‖_∞ < q` remains nonzero modulo `q` (`1 < q`) |
| 18 | `Obstructions.SplittingZeroDivisor` | `CycMod.fully_splitting_binary_zero_divisor_of_lt_pow` | Distinct `{0, 1}` challenges collide into zero divisors whenever `q < 2^d` |
| 19 | `Obstructions.SplittingZeroDivisor` | `CycMod.koalabearPrime_prime` | Lucas primality certificate for `p = 2,130,706,433` via `modPow` |
| 20 | `Obstructions.SplittingZeroDivisor` | `CycMod.koalabearZeta64_pow_64` | `699882112^64 ≡ -1 (mod 2130706433)` |
| 21 | `Obstructions.SplittingZeroDivisor` | `CycMod.koalabear_d64_sparse_binary_zero_divisor` | Weight-4 binary challenge zero-divisor witness over KoalaBear at `d = 64` |
| 22 | `Obstructions.SplittingZeroDivisor` | `CycMod.crt_invertible_of_all_factors_nonzero` | Complete CRT unit characterization across irreducible factors of `X^d + 1` |
| 23 | `Obstructions.SplittingZeroDivisor` | `CycMod.irreducible_factor_small_deg_invertible` | Every nonzero polynomial of `natDegree < k_0` is invertible in `CycMod d q` |
| 24 | `Obstructions.SplittingZeroDivisor` | `CycMod.short_challenge_supported_below_k0_invertible` | Short integer challenges supported below `k_0` project to units in `R_q` |
| 25 | `Obstructions.SplittingZeroDivisor` | `CycMod.partialSplitPrime193_prime` | Primality certificate for `q = 193` |
| 26 | `Obstructions.SplittingZeroDivisor` | `CycMod.omega193_pow_32` | `125^32 ≡ -1 (mod 193)` |
| 27 | `Obstructions.SplittingZeroDivisor` | `CycMod.partial_splitting_d64_q193_small_deg_invertible` | 32 irreducible quadratics mod `q = 193` make all nonzero `c_0 + c_1 X` units |
| 28 | `Obstructions.SplittingZeroDivisor` | `CycMod.partial_splitting_d64_q193_linear_unit_card` | Exact `193^2 - 1 = 37,248` pairwise-difference-invertible linear units in `CycMod 64 193` |
| 29 | `Obstructions.SplittingZeroDivisor` | `CycMod.irreducible_X_pow_two_pow_add_one_int` | Shifted Eisenstein irreducibility of `X^(2^κ) + 1` in `ℤ[X]` for all `κ` |
| 30 | `Obstructions.SplittingZeroDivisor` | `CycMod.hadamard_det_sq_le_prod_col_l2` | Pure-`ℚ`/`ℤ` Schur-complement Hadamard determinant bound `det(M)^2 ≤ ∏_j ∑_i M_{ij}^2` |
| 31 | `Obstructions.SplittingZeroDivisor` | `CycMod.ls18_partial_splitting_short_diff_invertible` | `[LS18]` norm-CRT short-difference invertibility when `(‖Δ‖_2^2)^d < q^(2 k_0)` (`‖Δ‖_2 < q^(1/e)`, `d = 2^κ`) |
| 32 | `Obstructions.SplittingZeroDivisor` | `CycMod.ls18_c64_47_and_c128_31_thresholds` | Concrete `[LS18]` thresholds for `C_{64,47}` (`q ≥ 2^35, e=8`) & `C_{128,31}` (`q ≥ 2^28, e=8`) |
| 33 | `Obstructions.SplittingZeroDivisor` | `CycMod.partial_split_q48_prime` | Lucas primality certificate for production `PARTIAL_SPLIT_Q48 = 2^48 - 527` |
| 34 | `Obstructions.SplittingZeroDivisor` | `CycMod.partial_split_q50_prime` | Lucas primality certificate for production `PARTIAL_SPLIT_Q50 = 2^50 - 591` |
| 35 | `Obstructions.SplittingZeroDivisor` | `CycMod.partial_split_q60_prime` | Lucas primality certificate for production `PARTIAL_SPLIT_Q60 = 2^60 - 399` |
| 36 | `Obstructions.SplittingZeroDivisor` | `CycMod.partial_split_q48_cert` | `Q48` partial-splitting (`q % 32 = 17`, `ord_{128}(q) = 8`) & `[LS18]` invertibility thresholds |
| 37 | `Obstructions.SplittingZeroDivisor` | `CycMod.partial_split_q50_cert` | `Q50` partial-splitting (`q % 32 = 17`, `ord_{128}(q) = 8`) & `[LS18]` invertibility thresholds |
| 38 | `Obstructions.SplittingZeroDivisor` | `CycMod.partial_split_q60_cert` | `Q60` partial-splitting (`q % 32 = 17`, `ord_{128}(q) = 8`) & `[LS18]` invertibility thresholds |
| 39 | `Obstructions.SplittingZeroDivisor` | `CycMod.irreducible_X_pow_eight_sub_C_of_mod32_eq_17` | Degree-`8` binomial irreducibility `Irreducible (X^8 - C ζ)` whenever `q % 32 = 17` and `ζ^8 = -1` |
| 40 | `Obstructions.SplittingZeroDivisor` | `CycMod.exists_deg8_irreducible_splitting_X64_add_one` | `X^64 + 1` splits into eight distinct monic irreducible degree-`8` factors over `ZMod q` (`q % 32 = 17`) |
| 41 | `Obstructions.SplittingZeroDivisor` | `CycMod.partial_split_mod32_eq_17_c64_47_isUnit` | Unconditional `IsUnit ((c₁ - c₂) mod q)` for all distinct `c₁, c₂ ∈ C_{64,47}` whenever `q % 32 = 17, q ≥ 2^35` |
| 42 | `Obstructions.SplittingZeroDivisor` | `CycMod.partial_split_q48_isUnit` | Unconditional unit invertibility on `C_{64,47}` modulo `PARTIAL_SPLIT_Q48 = 2^48 - 527` |
| 43 | `Obstructions.SplittingZeroDivisor` | `CycMod.partial_split_q50_isUnit` | Unconditional unit invertibility on `C_{64,47}` modulo `PARTIAL_SPLIT_Q50 = 2^50 - 591` |
| 44 | `Obstructions.SplittingZeroDivisor` | `CycMod.partial_split_q60_isUnit` | Unconditional unit invertibility on `C_{64,47}` modulo `PARTIAL_SPLIT_Q60 = 2^60 - 399` |
| 45 | `RangeProof.MonomialTable` | `RangeProof.constCoeff_mul_negacyclicConj_eq_l2NormSq` | Range-module quadratic constant-term identity `ct(a * conj(a)) = ‖a‖_2^2` |
| 46 | `RangeProof.MonomialTable` | `RangeProof.monomial_table_extract_exact` | `ct(encodeRangeInt d v * dualTablePoly d) = v` for all `\|v\| < d` |
| 47 | `RangeProof.MonomialTable` | `RangeProof.monomial_table_extract_mod_unique` | Collision-free mod-`q` range extraction whenever `2 * d ≤ q` |
| 48 | `RangeProof.MonomialTable` | `RangeProof.monomial_iff_l2Sq_le_one` | Bit-free characterization `a ∈ M_d^± ↔ ‖a‖_2^2 ≤ 1` |
| 49 | `RangeProof.MonomialTable` | `RangeProof.monomial_iff_constCoeff_conj_le_one` | Ring characterization `a ∈ M_d^± ↔ ct(a * conj(a)) ≤ 1` |
| 50 | `RangeProof.MonomialTable` | `RangeProof.balanced_base_b_decomp_exact` | Lossless `k`-digit balanced base-`b` reset (`‖D_j‖_∞ ≤ b / 2`) |
| 51 | `RangeProof.MonomialTable` | `RangeProof.tight_l1_saves_decomp_depth` | `4×` operator tightening at `d = 64, τ = 16` saves `1` base-`16` digit |
| 52 | `Folding.RelaxedExtraction` | `Folding.cyclotomic_two_fork_relaxed_extraction` | Exact two-fork relaxed & unrelaxed extraction under `IsUnit (c₁ - c₂)` |
| 53 | `Folding.RelaxedExtraction` | `Folding.cyclotomic_two_fork_relaxed_extraction_any` | `IsUnit`-free two-fork relaxed extraction with nonzero `c_bar mod q` |
| 54 | `Folding.RelaxedExtraction` | `Folding.cyclotomic_multi_fork_relaxed_extraction` | High-arity `L`-fork Vandermonde/adjugate relaxed & unrelaxed witness extraction |
| 55 | `Folding.RelaxedExtraction` | `Folding.ajtai_collision_yields_short_msis` | Short non-trivial Module-SIS solution from colliding openings (`2 * B < q`) |
| 56 | `Folding.RelaxedExtraction` | `Folding.multi_round_folding_norm_bound` | Uniform `r`-independent IVC/PCD norm stability across arbitrary rounds |
| 57 | `Folding.RelaxedExtraction` | `Folding.ivc_d64_b16_k3_tau16_steady_state` | Minimal `k = 3` steady-state IVC certificate (`B_steady = 512 ≤ 2,184`) |
| 58 | `Folding.RelaxedExtraction` | `Folding.ivc_d64_b32_k3_symphony_steady_state` | High-arity `Symphony` `L_eff = 16, b = 32, k = 3, τ = 47` steady state (`12,032 ≤ 16,912`) |
| 59 | `Folding.RelaxedExtraction` | `Folding.coordinatewise_multi_arity_two_fork_extraction` | Coordinate-wise `(L + 1)`-transcript extraction with arity-independent `‖c_l - c'_l‖_1` slack |
| 60 | `Bounds.TightChallengeSets` | `Bounds.card_boxFinset` | `#(boxFinset d B) = (2 * B + 1)^d` |
| 61 | `Bounds.TightChallengeSets` | `Bounds.d64_ternary_insufficient_for_128bit` | `3^64 < 2^102` ternary entropy deficit vs. `\|S_bar\| = 4^64 = 2^128` |
| 62 | `Bounds.TightChallengeSets` | `Bounds.c64_47_spec_operator_bound` | Order-2 Gelfand spectral challenge bound `‖c * w‖_2^2 ≤ 400 * ‖w‖_2^2` on `C_{64,47}^spec` |
| 63 | `Bounds.TightChallengeSets` | `Bounds.exactBoundedL1Card_eq_card_boundedL1Finset` | Soundness of pure-kernel Kronecker generating-function DP cardinality oracle |
| 64 | `Bounds.TightChallengeSets` | `Bounds.c64_47_exact_cardinality` | Exact 39-digit cardinality `\|C_{64,47}\| = 383160625793024273005785178638513741569` |
| 65 | `Bounds.TightChallengeSets` | `Bounds.d64_bounded_l1_challenge_set_cert` | `2^128 < \|C_{64,47}\|` with `47` / `94` bounds (`2.72×` / `2.04×` tighter) |
| 66 | `Bounds.TightChallengeSets` | `Bounds.global_challenge_phase_diagram_cert` | Global `(d, B, L)` Pareto phase transitions at `(64,2,47), (64,3,44), (128,1,31), (128,2,29)` |
| 67 | `Bounds.TightChallengeSets` | `Bounds.c64_47_two_cap_t13_cert` | `±2`-capped `C_{64,47,t≤13}` `> 2^128` phase transition (`t=12` fails) & `‖c‖_2^2 ≤ 73` |
| 68 | `Bounds.TightChallengeSets` | `Bounds.c64_47_unrank_rank_bijection` | Kernel-verified `65 × 48` DP table & strictly lexicographic `C_{64,47}` bijection |
| 69 | `Bounds.TightChallengeSets` | `Bounds.card_sparseTernaryFinset` | Exact `Finset` bijection `#(sparseTernaryFinset d w) = C(d, w) * 2^w` |
| 70 | `Bounds.TightChallengeSets` | `Bounds.d128_sparse_ternary_w31_challenge_set_cert` | `2^129 < \|C_{128,31}\|` with `31` / `62` bounds (`4.13×` tighter) & `4×` table range |
| 71 | `Bounds.TightChallengeSets` | `Bounds.c128_31_sampleInBall_uniform_cert` | 31-step 7-bit `& 0x7F` `SampleInBall` exact `31!`-fiber uniformity on `C_{128,31}` |
| 72 | `Bounds.TightChallengeSets` | `Bounds.latticefold_plus_eq28_and_beta_sis_tightening` | `LatticeFold+` Eq. (28) audit & `β_SIS < β_loose / 2` (`C_{64,47}`), `/ 3` (`C_{128,31}`) |
| 73 | `Folding.BlindFoldRenyi` | `Folding.renyi2_eq_one_add_chi2` | Exact Pearson `χ^2` identity `R_2(P \|\| Q) = 1 + ∑ Q * (P/Q - 1)^2` |
| 74 | `Folding.BlindFoldRenyi` | `Folding.renyi2_ge_one` | Pure-rational nonnegativity `1 ≤ R_2(P \|\| Q)` |
| 75 | `Folding.BlindFoldRenyi` | `Folding.renyi2_quadratic_cancellation` | First-order cancellation `\|P/Q - 1\| ≤ η → R_2(P \|\| Q) ≤ 1 + η^2` |
| 76 | `Folding.BlindFoldRenyi` | `Folding.renyi2_event_bound` | Lagrange sum-of-squares security bound `P(E)^2 ≤ R_2(P \|\| Q) * Q(E)` |
| 77 | `Folding.BlindFoldRenyi` | `Folding.renyi2_prod_multiplicative` | Exact tensor multiplicativity across independent product steps |
| 78 | `Folding.BlindFoldRenyi` | `Folding.one_add_pow_le_inv_one_sub` | Rational exponential bound `(1 + x)^n ≤ 1 / (1 - n * x)` |
| 79 | `Folding.BlindFoldRenyi` | `Folding.balancedCapacity_lt_pow` | `balancedCapacity b k < b^k` for all `b ≥ 2` |
| 80 | `Folding.BlindFoldRenyi` | `Folding.stat_distance_blinding_depth_blowup` | `σ_stat ≥ 2^138` overflows every `k < 28` at `b = 32`, forcing `k_stat ≥ 28` |
| 81 | `Folding.BlindFoldRenyi` | `Folding.renyi2_blinding_saves_decomp_depth` | `σ_renyi = 2^24` compresses `k = 28 -> 5` (`5.6×`) with `R_2^(2^20) ≤ 16/15 < 2` |
| 82 | `Folding.BlindFoldRenyi` | `Folding.renyi2_multi_round_2pow20_divergence_lt_two` | Distributional `2^20`-round Rényi-2 divergence bound `≤ 16/15 < 2` |
| 83 | `Folding.BlindFoldRenyi` | `Folding.renyi2_multi_round_2pow20_of_pointwise` | Pointwise-sensitivity `2^20`-round Rényi-2 corollary `≤ 16/15 < 2` for `η ≤ 2^(-12)` |
| 84 | `Folding.BlindFoldRenyi` | `Folding.renyi2_search_security_halving_cert` | Explicit Cauchy–Schwarz `2λ → λ` search-security preservation (`257b → 128b`) |
| 85 | `Folding.BlindFoldRenyi` | `Folding.renyi2_vector_blinding_k6_k7_cert` | Per-round PCD `m = 256` `k = 6` (`σ = 2^28`) & `Symphony` `L = 16` `k = 7` (`σ = 2^32`, `R_2 ≤ 16/15`) |
| 86 | `Folding.BlindFoldRenyi` | `Folding.renyi2_terminal_ivc_k4_k5_cert` | Terminal IVC decider `T_blind = 1, m = 256` dual-mode `k = 4` (`σ = 2^18`) & `k = 5` (`σ = 2^22`) |
| 87 | `Folding.BlindFoldRenyi` | `Folding.truncated_triangular_core_sensitivity` | Core-window truncated triangular pointwise sensitivity `≤ 14/11 * B_w/S < 4 * B_w/S` |
| 88 | `Folding.BlindFoldRenyi` | `Folding.split_limb_irwin_hall4_cert` | Split-limb odd/even zero-overflow 4-fold Irwin–Hall & Pearson–Fisher `3821/240 < 16` |
| 89 | `Folding.BlindFoldRenyi` | `Folding.zero_rejection_compact_support_renyi2_lower_bound` | Compact-support zero-rejection `1 + (B_w/S)^2` lower bound proving `k = 3, 4, 5` fail (`R_2 > 2`) |
| 90 | `Folding.BlindFoldRenyi` | `Folding.irwin_hall4_l2_gate_concentration_cert` | Discrete-product-PMF `l_2^2` norm gate & `< 2^(-399)` concentration tail (`E[R_L^4] = (9L^4 - 20L^2 + 11)/30`, deg-5 `expRatUpper`) |
| 91 | `Folding.BlindFoldRenyi` | `Folding.renyi2_search_security_halving_of_lt_two` | General `R_2 < 2` Cauchy–Schwarz `2λ → λ` search-security preservation (`257b → 128b`) |
| 92 | `Folding.BlindFoldRenyi` | `Folding.renyi2_prod_ivc_m4096_k4_cert` | Exact `m = 4,096` Terminal IVC (`limb_bits = 18, σ = 2^19, k = 4, R_2 ≤ 1.29 < 2`) |
| 93 | `Folding.BlindFoldRenyi` | `Folding.renyi2_prod_pcd_m5760_k6_cert` | Exact `m = 5,760, T = 2^20` PCD (`limb_bits = 28, σ = 2^29, k = 6, R_2 ≤ 1.43 < 2`) |
| 94 | `Folding.BlindFoldRenyi` | `Folding.renyi2_prod_pcd_m5760_k7_cert` | Exact `m = 5,760, T = 2^20` high-margin PCD (`limb_bits = 29, σ = 2^30, k = 7, R_2 ≤ 1.10 < 2`) |
| 95 | `Folding.BlindFoldRenyi` | `Folding.renyi2_prod_m5760_lb27_exceeds_two` | Upper-bound envelope witness: `(1 + 4 B_w²/L²)^N` at `limb_bits = 27, m = 5,760, T = 2^20` exceeds `4 > 2` |
| 96 | `Folding.BlindFoldRenyi` | `Folding.splitIrwinHall4_discrete_pmf_renyi2_bridge` | Unconditional discrete `splitIrwinHall4Count` PMF `renyi2Sum = 1 + χ²_disc ≤ 1 + 4 B_w²/L² = 1 + 16 B_w²/σ²` (`64 B_w ≤ L`) |
| 97 | `Folding.BlindFoldRenyi` | `Folding.truncTriCore_discrete_renyi2_cert` | Exact discrete truncated-triangular core PMF `renyi2Sum ≤ 1 + ((14/11) B_w/S)²` |
| 98 | `Folding.BlindFoldRenyi` | `Folding.splitIrwinHall4_discrete_pmf_lb27_lower_bound` | Unconditional pure-`ℚ` variational discrete-PMF `lb = 27` lower bound `R_2 > 285/100 > 2` |
| 99 | `Bridge.NorthstarNegacyclic` | `Bridge.nodal_H_eq_X_pow_sub_one` | Vanishing polynomial `∏_{j < N} (X - ω^j) = X^N - 1` on `H` |
| 100 | `Bridge.NorthstarNegacyclic` | `Bridge.natCast_N_ne_zero` | Automatic invertibility `(N : F) ≠ 0` from distinct `N`-th roots |
| 101 | `Bridge.NorthstarNegacyclic` | `Bridge.sum_nodeH_pow_eq_zero` | Power-sum orthogonality `∑_{j < N} (ω^j)^k = 0` for `0 < k < N` |
| 102 | `Bridge.NorthstarNegacyclic` | `Bridge.sum_eval_on_H_eq_mul_mod_coeff_zero` | `∑_{j < N} P(ω^j) = N * (P %ₘ (X^N - 1)).coeff 0` |
| 103 | `Bridge.NorthstarNegacyclic` | `Bridge.aurora_univariate_sumcheck_iff` | `∑_{j < N} P(ω^j) = 0 ↔ P = X * R + (X^N - 1) * Q` with `deg(R) < N - 1` |
| 104 | `Bridge.NorthstarNegacyclic` | `Bridge.coeffSideClaim_eq_sum_negacyclicEval` | Exact coefficient-domain vs. twisted negacyclic NTT evaluation duality |
| 105 | `Bridge.NorthstarNegacyclic` | `Bridge.northstar_univariate_sumcheck_completeness` | Perfect Northstar univariate sumcheck completeness for every challenge `α` |
| 106 | `Bridge.NorthstarNegacyclic` | `Bridge.northstar_soundness_root_bound` | Round-1 discrepancy root bound `≤ N - 1` against any false NTT table |
| 107 | `Bridge.NorthstarNegacyclic` | `Bridge.northstar_two_round_soundness_bound` | Adaptive two-round Schwartz–Zippel soundness bound `(N - 1) + (2N - 2) = 3N - 3` |
| 108 | `Bridge.NorthstarNegacyclic` | `Bridge.koalabear_X12_sub_3_reducible` | Explicit factorization of naive `X^12 - 3` over KoalaBear `F_p` (`c_0 = 2042456021`) |
| 109 | `Bridge.NorthstarNegacyclic` | `Bridge.koalabear_u4_sub_3_irreducible` | Irreducibility of `u^4 - 3` over KoalaBear `F_p` |
| 110 | `Bridge.NorthstarNegacyclic` | `Bridge.koalabear_v3_sub_v_sub_4_irreducible_over_fp4` | Rabin / Frobenius irreducibility of `v^3 - v - 4` over `KoalaBearFp4` |
| 111 | `Bridge.NorthstarNegacyclic` | `Bridge.koalabearFp12_univ_card_cert` | Inhabited `Field KoalaBearFp12` exact cardinality `Fintype.card KoalaBearFp12 = p^12` |
| 112 | `Bridge.NorthstarNegacyclic` | `Bridge.koalabearPsi20_negacyclic_root_cert` | Explicit `N = 2^20` twisted negacyclic root `ψ ∈ KoalaBearFp12` (`ψ^(2^20) = -1`) |
| 113 | `Bridge.NorthstarNegacyclic` | `Bridge.northstar_koalabear_ext12_bridge_cert` | Inhabited `KoalaBearFp12` Northstar bridge certificate (`(3·2^20 - 3)·2^128·2^220 < p^12`) |
| 114 | `Bridge.NorthstarNegacyclic` | `Bridge.dual_modulus_crt_lifting_unique` | 3-prime CRT non-wraparound (`2^90`) integer quotient-witness lifting uniqueness |
| 115 | `EndToEnd.ArcheLatCert` | `EndToEnd.modVec_foldLinear` | Modular projection homomorphism across `L`-arity `foldLinear` |
| 116 | `EndToEnd.ArcheLatCert` | `EndToEnd.ajtaiCommit_foldLinear_hom` | `CycMod d q`-homomorphic Ajtai verification for `L`-to-1 linear folding |
| 117 | `EndToEnd.ArcheLatCert` | `EndToEnd.foldLinear_linf_bound_tight` | Exact `L`-arity `l_∞` growth bound `(∑_{l < L} ‖c_l‖_1) * B_w` |
| 118 | `EndToEnd.ArcheLatCert` | `EndToEnd.foldLinear_c64_47_bound` | `L`-arity folding under `C_{64,47}` bounded by `L * 47 * B_w` |
| 119 | `EndToEnd.ArcheLatCert` | `EndToEnd.foldLinear_c128_31_bound` | `L`-arity folding under `C_{128,31}` bounded by `L * 31 * B_w` |
| 120 | `EndToEnd.ArcheLatCert` | `EndToEnd.foldLinear_l2Sq_bound_tight` | Cauchy-Schwarz `L`-arity quadratic bound `L * ∑ ‖c_l‖_1^2 * ‖w_l‖_2^2` |
| 121 | `EndToEnd.ArcheLatCert` | `EndToEnd.high_arity_symphony_decomp_savings` | `L = 3` (`b = 16`) & `L = 16` (`b = 32`) save `1` digit (`k = 3` vs. `k = 4`) |
| 122 | `EndToEnd.ArcheLatCert` | `EndToEnd.blinded_monomial_range_soundness` | Unified `k = 5` Rényi-2 blind decomposition + monomial extraction + `R_2 ≤ 16/15 < 2` |
| 123 | `EndToEnd.ArcheLatCert` | `EndToEnd.blinded_monomial_range_soundness_gen` | Generalized arbitrary-depth `(b, k)` blinded monomial range soundness |
| 124 | `EndToEnd.ArcheLatCert` | `EndToEnd.blinded_monomial_range_soundness_k4_k5_k6_k7_cert` | Instantiated `b = 32` blinded monomial range certificates for `k ∈ {4, 5, 6, 7}` |
| 125 | `EndToEnd.ArcheLatCert` | `EndToEnd.blinded_c64_47_two_fork_msis_cert` | Tight `94 * B_fold` extraction & `188 * B_fold` short MSIS under `IsUnit` (`C_{64,47}`) |
| 126 | `EndToEnd.ArcheLatCert` | `EndToEnd.blinded_c64_47_two_fork_relaxed_msis_cert` | `IsUnit`-free `94 * B_fold` relaxed extraction & `188 * B_fold` MSIS (`C_{64,47}`) |
| 127 | `EndToEnd.ArcheLatCert` | `EndToEnd.blinded_c64_47_spectral_l2_gated_msis_cert` | Iterated-Gelfand `C_{64,47}^spec` + `80 B_{2,blind}` two-fork collision MSIS extraction |
| 128 | `EndToEnd.ArcheLatCert` | `EndToEnd.blinded_c128_31_two_fork_msis_cert` | Tight `62 * B_fold` extraction & `124 * B_fold` short MSIS under `IsUnit` (`C_{128,31}`) |
| 129 | `EndToEnd.ArcheLatCert` | `EndToEnd.blinded_c128_31_two_fork_relaxed_msis_cert` | `IsUnit`-free `62 * B_fold` relaxed extraction & `124 * B_fold` MSIS (`C_{128,31}`) |
| 130 | `EndToEnd.ArcheLatCert` | `EndToEnd.archelat_v1_d64_c64_47_end_to_end_cert` | End-to-end `d = 64, C_{64,47}` + `k = 5` Rényi-2 (`≤ 16/15`) + `KoalaBearFp12` capstone |
| 131 | `EndToEnd.ArcheLatCert` | `EndToEnd.archelat_v1_d128_c128_31_end_to_end_cert` | End-to-end `d = 128, C_{128,31}` + `k = 5` Rényi-2 + `KoalaBearFp12` capstone |
| 132 | `EndToEnd.ArcheLatCert` | `EndToEnd.symphony_l16_c64_47_coord_fork_msis_cert` | `Symphony` `L = 16` (`17` transcripts) coordinate-wise `94`-slack MSIS (`β_SIS = 144,769,024`) |
| 133 | `EndToEnd.ArcheLatCert` | `EndToEnd.adaptive_splitIrwinHall4_supermartingale_bridge` | Full `H = 5,760 · 2^20 = 6,039,797,760` adaptive Doob/Ville discrete-PMF PCD bridge |
| 134 | `EndToEnd.ArcheLatCert` | `EndToEnd.archelat_v2_prod_ivc_m4096_k4_end_to_end_cert` | Quantified production Terminal IVC (`m = 4,096, k = 4, Q48, C_{64,47}^spec, < 2^-399` MGF) capstone |
| 135 | `EndToEnd.ArcheLatCert` | `EndToEnd.archelat_v2_prod_pcd_m5760_k6_end_to_end_cert` | Quantified production Per-Round PCD (`m = 5,760, T = 2^20, k = 6, Q60, Ville`) capstone |
| 136 | `EndToEnd.ArcheLatCert` | `EndToEnd.archelat_v2_prod_pcd_m5760_k7_end_to_end_cert` | Quantified 6-part Conservative High-Margin PCD (`m = 5,760, T = 2^20, k = 7, Q60, Ville`) capstone |
| 137 | `GoldenEmit` | `GoldenEmit.golden_ssot_constants_cert` | Kernel-certified `1,467`-byte Single-Source-of-Truth JSON parameter manifest (`0`-byte diff) |
| 138 | `Folding.AdaptiveTranscriptSupermartingale` | `roundDown_le_exact` | **Pure-`Init` `[]` zero-axiom**: conservative dyadic floor `roundDown ≤ exact` |
| 139 | `Folding.AdaptiveTranscriptSupermartingale` | `adaptive_renyi2_supermartingale_optional_stopping` | **Pure-`Init` `[]` zero-axiom**: adaptive-tree Doob optional stopping `E_Q[M_τ] ≤ M_0 ≤ 1` |
| 140 | `Folding.AdaptiveTranscriptSupermartingale` | `adaptive_pcd_ville_anytime_bound` | **Pure-`Init` `[]` zero-axiom**: discrete Ville maximal inequality `Pr_Q[sup M_t ≥ α] ≤ M_0 / α` |
| 141 | `Folding.AdaptiveTranscriptSupermartingale` | `adaptive_renyi2_likelihood_tree_sound` | **Pure-`Init` `[]` zero-axiom**: conditional step-Rényi-2 adaptive supermartingale compiler |
| 142 | `Folding.AdaptiveTranscriptSupermartingale` | `qPow_valid` | **Pure-`Init` `[]` zero-axiom**: rational power monotonicity & validity in bare `Init` |
| 143 | `Folding.AdaptiveTranscriptSupermartingale` | `qCauchySchwarz2` | **Pure-`Init` `[]` zero-axiom**: exact discrete Cauchy–Schwarz inequality over `ℚ` |
| 144 | `Folding.AdaptiveTranscriptSupermartingale` | `uniformStepCap_implies_stoppedCapBounded` | **Pure-`Init` `[]` zero-axiom**: uniform step Rényi-2 cap implies stopped-tree cap bound |
| 145 | `Folding.AdaptiveTranscriptSupermartingale` | `stoppedEventProbP_sq_le_stoppedRenyi2Sum_mul_probQ` | **Pure-`Init` `[]` zero-axiom**: stopped-tree `P(E)^2 ≤ R_2(τ) · Q(E)` Cauchy–Schwarz bound |
| 146 | `Folding.AdaptiveTranscriptSupermartingale` | `stoppedRenyi2Sum_le_cap` | **Pure-`Init` `[]` zero-axiom**: stopped Rényi-2 sum bounded by cumulative cap `Γ_max` |
| 147 | `Folding.AdaptiveTranscriptSupermartingale` | `adaptive_stopped_tree_renyi2_event_transfer` | **Pure-`Init` `[]` zero-axiom**: end-to-end adaptive stopped-tree Rényi-2 event transfer |
| 148 | `Folding.AdaptiveTranscriptSupermartingale` | `threeBranchPcdSpec_valid` | **Pure-`Init` `[]` zero-axiom**: non-vacuous valid 3-branch adaptive PCD transcript witness (dispersive `(2/3, 4/3)` branch-2) |
| 149 | `Folding.AdaptiveTranscriptSupermartingale` | `threeBranchPcdSpec_capBounded` | **Pure-`Init` `[]` zero-axiom**: 3-branch adaptive PCD witness satisfies stopped-tree cap bound |
| 150 | `Folding.AdaptiveTranscriptSupermartingale` | `witness_adaptive_three_branch_pcd_renyi2` | **Pure-`Init` `[]` zero-axiom**: instantiated 3-branch adaptive PCD optional-stopping bound |
| 151 | `Ring.FixedWidthArithmeticCert` | `vec_l2NormSq_u128_no_overflow` | **Pure-`Init` `[]` zero-axiom**: exact `u128` `ℓ_2^2` accumulation without overflow |
| 152 | `Ring.FixedWidthArithmeticCert` | `negacyclic_i128_wrapping_eq_exact` | **Pure-`Init` `[]` zero-axiom**: hardware wrapping `i128` negacyclic mul bit-exact with `ℤ[X]/(X^D+1)` |
| 153 | `Ring.FixedWidthArithmeticCert` | `negacyclic_i128_production_regimes_cert` | **Pure-`Init` `[]` zero-axiom**: production `D ≤ 128`, `k ∈ {3..7}` `i128` no-wraparound cert |
| 154 | `Ring.FixedWidthArithmeticCert` | `unbounded_i128_wraparound_escape_witness` | **Pure-`Init` `[]` zero-axiom**: constructive `a_0 = 2^64` silent `i128` wraparound escape witness |
| 155 | `Ring.FixedWidthArithmeticCert` | `barrettReduce128_exact_and_sign_safe` | **Pure-`Init` `[]` zero-axiom**: 62-bit Barrett reduction exact & sign-shift-safe (`0 ≤ r < 2q ≤ 2^63`) |
| 156 | `Ring.FixedWidthArithmeticCert` | `barrettReduce192_no_u128_overflow` | **Pure-`Init` `[]` zero-axiom**: 192-bit Barrett delayed accumulation zero `u128` overflow |
| 157 | `Ring.FixedWidthArithmeticCert` | `witness_barrett128_and_192_production_primes` | **Pure-`Init` `[]` zero-axiom**: instantiated Barrett-128/192 witness for `Q48`/`Q50`/`Q60`/`KoalaBear` |
| 158 | `Verifier.ExecutableFoldingVerifier` | `verifyBlindFoldTranscript_ok_iff` | **Pure-`Init` `[]` zero-axiom**: bijective soundness & completeness of `8/8`-gate fail-closed verifier |
| 159 | `Verifier.ExecutableFoldingVerifier` | `verifyBlindFoldTranscript_width_pregate_first` | **Pure-`Init` `[]` zero-axiom**: `WitnessWidthOverflow` enforced strictly prior to `L2GateExceeded` |
| 160 | `Verifier.ExecutableFoldingVerifier` | `sample_valid_transcript_accepts` | **Pure-`Init` `[]` zero-axiom**: constructive valid transcript acceptance witness |
| 161 | `Verifier.ExecutableFoldingVerifier` | `witness_partial_split_primes_and_rejections` | **Pure-`Init` `[]` zero-axiom**: 12-base 64-bit Miller–Rabin + `q % 32 = 17` accepts `Q48/Q50/Q60` & rejects `561`/KoalaBear |
| 162 | `Verifier.ExecutableFoldingVerifier` | `all_verifier_errors_reachable` | **Pure-`Init` `[]` zero-axiom**: constructive reachability of all `8/8` `VerifierError` codes (`0` dead variants) |
| 163 | `Bounds.GershgorinSpectralCert` | `gershgorin_negacyclic_gram_psd_sound` | **Pure-`Init` `[]` zero-axiom**: Gershgorin diagonal dominance certifies negacyclic Gram PSD |
| 164 | `Bounds.GershgorinSpectralCert` | `checkGershgorinGramB_sound` | **Pure-`Init` `[]` zero-axiom**: executable Boolean Gershgorin checker soundness |
| 165 | `Bounds.GershgorinSpectralCert` | `witness_gershgorin_ternary_challenge_psd` | **Pure-`Init` `[]` zero-axiom**: concrete ternary challenge Gram PSD witness |

## `#![no_std]` Rust Prover/Verifier Reference Engine (`rust/arche-lat-core`)

`arche-lat-core` (`9,287` net `.rs` LOC = `5,606` `src/` + `3,681` `tests/`) implements every algebraic operator from `ArcheLat` with `#![no_std]`, `#![forbid(unsafe_code)]`, empty `[dependencies]`, zero IEEE-754 types, division-free 64-bit Barrett reduction on KoalaBear `p = 2,130,706,433` (`μ = 8,657,571,868`) plus single-subtraction (`0 ≤ r < 2q ≤ 2⁶³`) 128-bit division-free Barrett reduction and register-resident `I192` delayed accumulation (`128(q - 1)² < 2¹³¹ < 2¹⁹²`) for 48b–60b production lattice moduli (`Q48`, `Q50`, `Q60`), width-certified branchless `vec_sub_wrapping` (`extract_msis_collision`) and `CycPoly::sub_wrapping` (`blind_fold_verify_l2_gated_detailed` Gate 6, `7.75×` `i128` safety margin at `K ≤ 25`), fixed-trip secret-independent witness loops with non-short-circuiting bitwise `|`/`&` across `blind_fold_renyi_generic` (`0` `||`/`&&`/`?`, `719` ARM64 instructions with `0` forward conditional branches; `9/9` prover kernels verified at `0` forward conditional branches under ARM64 `--emit=asm`, `5` surviving secret scrubbers + `Shake256Xof::Drop`, and `8/8` negative + `1/1` positive `16`-arm `Q80.48` Ville timing gates), `8/8`-gate panic-free checked verifiers (`VerifyError` 1-to-1 with Lean `VerifierError`), a self-contained NIST FIPS 202 `SHAKE256` XOF, split-limb odd/even-`B_w` zero-rejection 4-fold Irwin–Hall Rényi-2 mask sampling (`limb_bits = 18 / 28 / 29`), exact DP (`48.0 KiB` default and `768-B` streaming `--features compact-dp`), order-2 Gelfand spectral filtering (`C_{64,47}^spec`), and `SampleInBall` uniform challenge samplers, verified by **`9` test functions across `2` test suites** (`8` in `parity_and_bench.rs` + `1` in `ville_ct_gate.rs`; `cargo test --features compact-dp` runs all `9`, while `--test parity_and_bench --features compact-dp` runs the `8` parity tests), explicit Simulator forgery rejection, deterministic `10^6`-sample `C_{64,47}^spec` verification, and `27/27` adversarial forgery, soundness, and `catch_unwind` anti-panic DoS probes.

### Measured Release Comparative Benchmarks (`rustc --release`, Apple M3 Max)

#### 1. Challenge-Set Operator, Gelfand Spectral Filter & Difference-Slack Audit (`1,000` `SHAKE256` Pairs, `‖w‖_∞ = 1,024`, Fixed-Trip CT Witness Multiply)

| Challenge Family | Ring Dim `d` | Entropy | Certified `‖c‖_op` / `‖C - C‖_op` | Empirical Norm / Draws | Sample + 2 CT Muls (`μs`) |
| :--- | ---: | :--- | :--- | :--- | ---: |
| `LatticeFold+` `S_bar = {-1,0,1,2}^64` | `64` | `128.00` bits | `‖c‖₁ ≤ 128`, `Δ₁ ≤ 192` | Emp. `‖c‖₁ ≤ 81`, `Δ₁ ≤ 108` | `30.18` |
| **`ArcheLat` `C_{64, 47}` (DP Uniform)** | `64` | `128.17` bits | **`‖c‖₁ ≤ 47`, `Δ₁ ≤ 94`** (`2.72×` / `2.04×` tighter) | Emp. `‖c‖₁ ≤ 47`, `Δ₁ ≤ 86` (`768 B` `compact-dp`) | **`26.42`** |
| **`ArcheLat` `C_{64, 47}^spec` (Gelfand `r = 2`)** | `64` | `≥ 128.03` bits (`99.9999%` CP) | **`‖c‖₂,op ≤ 20`** (`‖c·w‖₂² ≤ 400 ‖w‖₂²`) | **`1.10` draws/ch** (`908,828 / 10⁶`); emp. `(‖c·w‖₂/‖w‖₂)² ≤ 109.16 ≤ 400` | `85.30` |
| **`ArcheLat` `C_{128, 31}` (`SampleInBall`)** | `128` | `129.62` bits | **`‖c‖₁ = 31`, `Δ₁ ≤ 62`** (`4.13×` / `3.10×` tighter) | Exact `‖c‖₁ = 31`, `Δ₁ ≤ 62` | `85.16` |

#### 2. Production `≥ 128b-Q` Core-SVP Lattice Dimensions & 3-Way HVZK Trade-Off (`β_SIS = 80 B_{2,blind}`, Warmed-Up M3 Max Medians)

*Security-model, `verify_monomials` modes & Core-SVP sensitivity scope: Rényi-2 blinding (`k = 4, 6, 7`) provides **Search-Game Witness-Hiding** (`P(E) ≤ √(R₂ · Q(E))` with `R₂ < 2` and `2λ → λ` Core-SVP compensation) with `0%` aborts, reported alongside both `B_digits / B_commit^(+2)` dual proof sizes and 4-constant Core-SVP sensitivity (`0.292 / 0.265 / 0.257 / 0.2075 β`, Unconstrained / Clamped). In the latency columns (`vm=F / T`), `verify_monomials = false` (`vm=F`, scalar digit-check mode) executes scalar balanced-digit range checking (`|D_{u,j}| ≤ 16`) plus full Ajtai digit and payload commitment recomposition (`73.72 / 171.83 / 212.44 ms` Prover; `54.14 / 153.54 / 175.35 ms` Verifier), whereas `verify_monomials = true` (`vm=T`) additionally runs full per-coordinate `d × d` negacyclic monomial lookup-table encoding and constant-term extraction `ct(u_v · ψ)` (`737.13 / 1,340.53 / 1,858.26 ms` Prover; `608.68 / 1,399.94 / 1,536.80 ms` Verifier). Witness-level `2⁻¹²⁸` statistical flooding (`k = 28`) fails over `Q48`/`Q60` (`144.85b`/`145.09b`); Digit-level Statistical HVZK (`k = 28`, `28` digit checks) yields `52.50 KiB` digits / `56.25 KiB` total (for both IVC and PCD, since `5×48 = 4×60 = 240`); Rejection-sampling HVZK (`[Lyu12, Dal26]`) yields `33.75/47.25` (IVC) and `35.16/49.22 KiB` (PCD) at `63.34%` abort (`ℓ₂`-Gaussian; `0.35%` bimodal) or `54.00/72.00` and `56.25/75.00 KiB` at `8.00%` abort (dimension-scaled `ℓ∞`-box `B_box = 12 m B_w`, `k_rej = 6`; naive per-coordinate `12 B_w` collapses at `(11/12)^m = 2⁻⁵¹⁴.²` / `2⁻⁷²³.¹`).*

| Protocol / Blinding Regime | Parameters `(d, κ, n, q)` | Post-`R₂` Core-SVP (`0.257 β`, Unc./Cl.) | Dual Size `B_dig / B_com^(+2)` | Prover (`vm=F / T`) | Verifier (`vm=F / T`) | Core-SVP `0.292 / 0.265 / 0.2075` (Unc.) |
| :--- | :--- | :---: | ---: | ---: | ---: | :--- |
| **`Symphony` `L = 16` Unblinded** | `(64, 14, 64, Q50)` | **`164.74b Q`** (`β = 641`) | **`k = 3`** | **`4.69 ms`** | **`7.01 ms`** | `187.17b / 169.87b / 133.01b` |
| **Terminal IVC (`T = 1, m = 4,096, k = 4`)** | `(64, 26, 64, Q48)` | **`133.97b / 150.68b Q`** (`R₂ < 1.2840`) | **`39.00 / 58.50 KiB`** | **`73.72 / 737.13 ms`** | **`54.14 / 608.68 ms`** | `152.24b / 138.15b / 108.13b` |
| **Per-Round PCD (`T = 2²⁰, m = 5,760, k = 6`)** | `(64, 37, 90, Q60)` | **`132.49b / 141.48b Q`** (`R₂ < 1.4213`) | **`104.06 / 138.75 KiB`** | **`171.83 / 1,340.53 ms`** | **`153.54 / 1,399.94 ms`** | `150.56b / 136.62b / 106.92b` |
| **High-Margin PCD (`T = 2²⁰, m = 5,760, k = 7`)** | `(64, 38, 90, Q60)` | **`128.82b / 137.82b Q`** (`R₂ < 1.0919`) | **`124.69 / 160.31 KiB`** | **`212.44 / 1,858.26 ms`** | **`175.35 / 1,536.80 ms`** | `146.37b / 132.83b / 104.00b` |

#### 3. Ring Kernels, Pedagogical Micro-Parity & `Northstar` KoalaBear `F_{p^12}` Sumcheck

*Note: Verifier timings (`†`) measure an uncached Transparent Parity Verifier performing full linear-size algebraic recomputation (`c_ℓ ∈ C_{64,47}` / canonicality checks in `fold_verify` and `2N` `F_{p^12}` polynomial checks in `Northstar`), prior to `O(1)`-query outer PCS compilation (`northstar_verify_oracle_point`).*

| Operation / Protocol | Parameters | Warmed-Up Prover / Exec Median | Verifier Median (`†`) | Certified Guarantee |
| :--- | :--- | ---: | ---: | :--- |
| `CycPoly<64>` / `CycPoly<128>` `mul_negacyclic_bounded_wrapping` | `d = 64 / 128`, scalar `O(d²)` `i128` | `4.53 μs` (IQR `13 ns`) / `18.76 μs` | — | Exact CT `ℤ[X]/(X^d + 1)` (`56` ARM64 insns, `0` fwd-br) |
| `Symphony` `L = 16` Pedagogical Fold | `d = 64, κ = 2, n = 4, C_{64,47}` | `295 μs` | `725 μs`† | `‖w_fold‖_∞ ≤ 12,032 ≤ 16,912` (`k = 3`); `(L+1)`-fork slack `≤ 94` |
| Pedagogical Blind Folding (`k = 6 / 5 / 4` vs. `k = 28`) | `d = 64, κ = 2, n = 4, m = 256, Q48` | `434 / 385 / 342 μs` vs. `1,369 μs` | `8/8` gates PASS | **`3.15× / 3.55× / 3.99×` speedup** (Reg-Resident `I192`) |
| `Northstar` Sumcheck (`N = 64 / 256 / 1024 / 4096`) | KoalaBear `F_{p^12}` (`c = 4`, Barrett) | `92 μs` / `381 μs` / `1.61 ms` / `6.98 ms` | `126 μs` / `498 μs` / `1.96 ms` / `7.93 ms`† | Inhabited `KoalaBearFp12`, `> 348b` adaptive 2-round margin |

## Reproduction Protocol (Online Cache vs. Air-Gapped Offline), CT & Axiom Audit

```bash
# 1. Build all 15 Lean 4.36.0 files and run strict warning-as-error axiom audit (165/165 theorems; 28 [] zero-axiom)
#    (Lightweight source package without multi-GB precompiled Mathlib .olean files: on a network-connected host, run
#     `lake exe cache get` once before `lake build`; in an air-gapped environment, supply a pre-populated .lake/ cache directory.)
lake build
lake env lean -DwarningAsError=true ArcheLat.lean
lake env lean -DwarningAsError=true ArcheLat/AxiomAudit.lean

# 2. Build and run the zero-dependency #![no_std] Rust test functions (9 across 2 suites), 27+ probes, 10^6 C_{64,47}^spec, Ville CT & benches
#    (--features compact-dp runs all 9 test functions; --test parity_and_bench --features compact-dp runs the 8 parity tests)
RUSTFLAGS="-D warnings" cargo test --manifest-path rust/arche-lat-core/Cargo.toml --offline --release -- --nocapture --test-threads=1
RUSTFLAGS="-D warnings" cargo test --manifest-path rust/arche-lat-core/Cargo.toml --offline --release --features compact-dp -- --test-threads=1
RUSTFLAGS="-D warnings" cargo test --manifest-path rust/arche-lat-core/Cargo.toml --offline --release --features compact-dp --test parity_and_bench -- --test-threads=1

# 3. Run the pure-Fraction SSOT/Core-SVP frontier & 7/7 1-Hot sabotage verifier + ARM64 --emit=asm & 8/8+1 Ville CT gate
python3 -B scripts/verify_parameter_frontier_and_guards.py
python3 -B scripts/verify_ct_asm_and_ville_gate.py
```

Every theorem audited by `lake env lean -DwarningAsError=true ArcheLat/AxiomAudit.lean` reports exact foundational axiom stratification (`28` pure-`Init` `[]` zero-axiom audited / `201` public `theorem` declarations + `2` `[propext, Quot.sound]` + `135` `[propext, Classical.choice, Quot.sound]`):
```text
'ArcheLat.<pure_init_theorem>' does not depend on any axioms
'ArcheLat.<constructive_theorem>' depends on axioms: [propext, Quot.sound]
'ArcheLat.<mathlib_theorem>' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Primary Bibliography

1. Vadim Lyubashevsky and Gregor Seiler, *Short, Invertible Elements in Partially Splitting Cyclotomic Rings and Applications to Lattice-Based Zero-Knowledge Proofs*, Advances in Cryptology -- EUROCRYPT 2018 / IACR Cryptology ePrint Archive `2017/523`, 2018.
2. Dan Boneh and Binyi Chen, *LatticeFold+: Faster, Simpler, Shorter Lattice-Based Folding for Succinct Proof Systems*, Advances in Cryptology -- CRYPTO 2025 / IACR Cryptology ePrint Archive `2025/247`, 2025.
3. Binyi Chen, *Symphony: Scalable SNARKs in the Random Oracle Model from Lattice-Based High-Arity Folding*, IACR Cryptology ePrint Archive `2025/1905` (ASIACRYPT 2026), 2025.
4. Wilson Nguyen and Srinath Setty, *Neo: Lattice-based folding scheme for CCS over small fields and pay-per-bit commitments*, IACR Cryptology ePrint Archive `2025/294` (and *Neo and SuperNeo*, CRYPTO 2026 / `2026/242`), 2025--2026.
5. Luca Dall'Ava, *LatticeBlindFold: A Lattice-Based Analogue of NovaBlindFold*, IACR Cryptology ePrint Archive `2026/1857`, September 2026.
6. Yeoh Wei Zhu, Shaltiel Eloul, Yash Satsangi, and Rob Otter, *Northstar: Efficient Verifiable Negacyclic Polynomial Arithmetic with Applications to Encrypted Lattice-based Multi-Asset ERC-20 and Verifiable FHE*, `arXiv:2611.34417` (Financial Cryptography and Data Security -- FC 2027), November 2026.

## Enterprise Licensing, Custom Formal Verification & Grants

The reference Lean 4 proofs and portable scalar `#![no_std]` Rust engine in this repository are dual-licensed under `Apache-2.0 OR MIT`. For commercial deployment, protocol audits, or milestone sponsorship, engage **Arche Research** directly:

- **Custom Formal Verification & Protocol Mechanization:** Zero-`sorry` Lean 4 verification for cyclotomic folding schemes, Module-SIS/LWE parameter certification, and verifiable FHE circuits.
- **Commercial SIMD/GPU Backends & Enterprise SLAs:** Production-hardened `AVX-512` / `NEON` / `Metal` / `CUDA` lattice-folding backends, `wasm32` client verifiers, and commercial support/indemnification packages.
- **Public-Goods Ecosystem Grants:** Direct sponsorship for Milestones M1–M4 in [`docs/ARCHELAT_TECHNICAL_NOTE.md`](docs/ARCHELAT_TECHNICAL_NOTE.md) (ZK-IVC prover + outer PCS, QROM Fiat-Shamir Lean proofs, mechanized Aeneas Rust-to-Lean verification, and hardware-accelerated `ArcheLat-CAVP`).
- **Contact:** [arche-research.org/#engage](https://arche-research.org/#engage) · Enterprise & Licensing: [`enterprise@arche-research.org`](mailto:enterprise@arche-research.org) · Grants: [`grants@arche-research.org`](mailto:grants@arche-research.org) · Security: [`security@arche-research.org`](mailto:security@arche-research.org)

## Citation

Metadata is provided in [`CITATION.cff`](CITATION.cff) (CFF 1.2.0):

```bibtex
@software{dong2026archelat,
  author       = {Dong, Stella Tingjin},
  title        = {{ArcheLat}: Machine-Verified Cyclotomic Lattice Folding --- Splitting Obstructions, Tight Spectral Challenge Sets, Unconditional Discrete R\'enyi-2 Blind Folding, and Negacyclic Coefficient--{NTT} Bridges},
  version      = {1.2.0},
  year         = {2026},
  month        = dec,
  doi          = {10.5281/zenodo.25324726},
  url          = {https://github.com/arche-research/arche-lat},
  note         = {Arche Research, ORCID: 0009-0003-0636-4761},
  license      = {Apache-2.0 OR MIT}
}
```

## License

Copyright (c) 2026 Stella Tingjin Dong.

Dual-licensed under either the [Apache License, Version 2.0](LICENSE-APACHE) or the [MIT License](LICENSE-MIT), at your option.
