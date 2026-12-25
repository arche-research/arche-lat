// Copyright (c) 2026 Stella Tingjin Dong.
// Dual-licensed under Apache-2.0 OR MIT.

#![no_std]
#![forbid(unsafe_code)]

//! `arche-lat-core` v1.0.0: Pure-integer `#![no_std]` reference prover/verifier engine for
//! cyclotomic lattice folding (`Z[X]/(X^d + 1)` and `(Z/qZ)[X]/(X^d + 1)`), bit-free monomial-table
//! range extraction, tight 128-bit challenge sets (`C_{64, 47}`, `C_{64, 47}^{spec}`, and
//! `C_{128, 31}`), search-game witness-hiding Renyi-2 blind folding (`k = 4..5` terminal
//! single-prover IVC, `k = 5` single-coordinate, and `k = 6..7` per-round PCD vs. statistical HVZK
//! flooding `k = 28`), and the `Northstar` univariate negacyclic Coefficient <-> NTT sumcheck
//! bridge over KoalaBear extension fields.

pub mod challenges;
pub mod folding;
pub mod monomial;
pub mod northstar;
pub mod ring;

/// The 31-bit KoalaBear NTT prime `p = 2^31 - 2^24 + 1 = 2,130,706,433`.
pub const KOALABEAR_P: u64 = 2_130_706_433;

/// Precomputed 64-bit Barrett multiplier `floor(2^64 / KOALABEAR_P) = 8,657,571,868`
/// (`0x2_0408_101c`), enabling exact division-free and branchless modular reduction on `[0, 2^63)`.
pub const KOALABEAR_BARRETT_MU: u64 = 8_657_571_868;

/// Canonical KoalaBear primitive 128-th root of unity `3^((p - 1) / 128) mod p = 699,882,112`
/// (`ZETA64^64 == p - 1 == -1 mod p`, exact multiplicative order `128`).
pub const KOALABEAR_ZETA64: u64 = 699_882_112;

/// Primitive 128-th root of unity in `Z/pZ` witnessing the weight-4 binary challenge collision
/// `(X^7 + X^11 + X^26 + X^31) - (1 + X^3 + X^10 + X^18)` in `ArcheLat.CycMod`.
pub const KOALABEAR_COLLISION_ZETA64: u64 = 699_882_112;

/// Partial-splitting modulus `q = 193 = 3 * 64 + 1` where `X^64 + 1` splits into 32 irreducible
/// quadratics and every nonzero linear challenge `c_0 + c_1 X` is invertible.
pub const PARTIAL_SPLIT_Q193: u64 = 193;

/// Canonical 48-bit 8-slot partial-splitting prime `q = 2^48 - 527 = 281,474,976,710,129`
/// (`q == 17 mod 32`, `ord_128(q) = 8`, `X^64 + 1` splits into 8 degree-8 irreducibles over `F_q`).
pub const PARTIAL_SPLIT_Q48: u64 = 281_474_976_710_129;

/// Canonical 50-bit 8-slot partial-splitting prime `q = 2^50 - 591 = 1,125,899,906,842,033`
/// (`q == 17 mod 32`, `ord_128(q) = 8`, `ord_256(q) = 16`, 8-slot partial NTT on `d in {64, 128}`).
pub const PARTIAL_SPLIT_Q50: u64 = 1_125_899_906_842_033;

/// Canonical 60-bit 8-slot partial-splitting prime `q = 2^60 - 399 = 1,152,921,504,606,846,577`
/// (`q == 17 mod 32`, `ord_128(q) = 8`, supporting 128-bit quantum Core-SVP security for `k = 6..7`
/// Search-Game Witness-Hiding (Renyi-2) per-round PCD).
pub const PARTIAL_SPLIT_Q60: u64 = 1_152_921_504_606_846_577;

/// Primary cyclotomic ring dimension `d = 64` (`LatticeFold+` Sec. 5.3 baseline & `C_{64, 47}`).
pub const D64: usize = 64;

/// Extended power-of-two cyclotomic ring dimension `d = 128` (`C_{128, 31}`).
pub const D128: usize = 128;

/// Balanced decomposition radix `b = 32` (`digits in [-16, 16]`).
pub const B_RADIX: u128 = 32;

/// Iterated Gelfand `l_2 -> l_2` spectral operator norm ceiling `B_spec = 20` on `C_{64, 47}^{spec}`.
pub const GELFAND_SPEC_BOUND: u128 = 20;

/// Order-`r = 1` Gelfand certificate bound `||(c * conj(c))^2||_1 <= 20^4 = 160,000`.
pub const GELFAND_R1_L1_MAX: u128 = 160_000;

/// Order-`r = 2` Gelfand certificate bound `||(c * conj(c))^4||_1 <= 20^8 = 25,600,000,000`
/// (`> 90.3%` acceptance on `C_{64, 47}`, certifying `|C_{64, 47}^{spec}| > 2^128` and `||c||_op <= 20`).
pub const GELFAND_R2_L1_MAX: u128 = 25_600_000_000;

/// Exact two-fork Module-SIS collision multiplier `16` (`400 * ||w0_alt - w0_bar||_2^2 <= 16 * 20^2 * B_gate_400`,
/// i.e., `beta_SIS = 80 * B_{2, blind}`, matching `ArcheLatCert.lean`).
pub const MSIS_L2_SQ_COLLISION_MULT: u128 = 16;

/// Production Ajtai module rank `kappa = 26` for Terminal IVC `k = 4` (`d = 64, n = 64, Q48`),
/// achieving `>= 128.00b` post-Renyi-2 quantum Core-SVP under both Chailloux-Loyer 2021 (`0.257 * beta`:
/// `133.97b` unconstrained, `150.68b` clamped) and ADPS16 (`0.265 * beta`: `138.15b` / `155.37b`)
/// at `beta_SIS = 80 * B_{2, blind}` (`39.000 KiB` digit-commitment proof).
pub const PROD_IVC_K4_KAPPA: usize = 26;

/// Production Ajtai module rank `kappa = 37` for Per-Round PCD `k = 6` (`d = 64, n = 90, Q60, T = 2^20`),
/// achieving `>= 128.00b` post-Renyi-2 quantum Core-SVP under both Chailloux-Loyer 2021 (`0.257 * beta`:
/// `132.49b` unconstrained, `141.48b` clamped) and ADPS16 (`0.265 * beta`: `136.62b` / `145.89b`)
/// at `beta_SIS = 80 * B_{2, blind}` (`104.063 KiB` digit-commitment proof).
pub const PROD_PCD_K6_KAPPA: usize = 37;

/// Production Ajtai module rank `kappa = 38` for High-Margin Per-Round PCD `k = 7` (`d = 64, n = 90, Q60, T = 2^20`),
/// achieving `>= 128.00b` post-Renyi-2 quantum Core-SVP under both Chailloux-Loyer 2021 (`0.257 * beta`:
/// `128.82b` unconstrained, `137.82b` clamped) and ADPS16 (`0.265 * beta`: `132.83b` / `142.11b`)
/// at `beta_SIS = 80 * B_{2, blind}` (`124.688 KiB` digit-commitment proof).
pub const PROD_PCD_K7_KAPPA: usize = 38;

/// Apples-to-apples 128-bit quantum (`0.257 * beta`) Ajtai module rank `kappa_hvzk = 16` for
/// Statistical HVZK (`k_stat = 28`, no `2 * lambda -> lambda` Renyi-2 halving) on `(d = 64, n = 64, Q48)`
/// (`168.000 KiB`, `4.308x` vs. `39.000 KiB`).
pub const PROD_IVC_K4_KAPPA_HVZK: usize = 16;

/// Apples-to-apples 128-bit quantum (`0.257 * beta`) Ajtai module rank `kappa_hvzk = 22` for
/// Statistical HVZK (`k_stat = 28`) on `(d = 64, n = 90, Q60)` at `k = 6` collision scale
/// (`288.750 KiB`, `2.775x` vs. `104.063 KiB`).
pub const PROD_PCD_K6_KAPPA_HVZK: usize = 22;

/// Apples-to-apples 128-bit quantum (`0.257 * beta`) Ajtai module rank `kappa_hvzk = 23` for
/// Statistical HVZK (`k_stat = 28`) on `(d = 64, n = 90, Q60)` at `k = 7` collision scale
/// (`301.875 KiB`, `2.421x` vs. `124.688 KiB`).
pub const PROD_PCD_K7_KAPPA_HVZK: usize = 23;

/// Unblinded `Symphony` `L = 16` baseline Ajtai module rank `kappa = 14` on `(d = 64, n = 64, Q50)`.
pub const SYMPHONY_L16_KAPPA: usize = 14;

/// Balanced base-32 digit depth `k_term = 4` under terminal single-prover IVC Renyi-2 blind folding:
/// - Pedagogical `m = 256` (`d = 64, n = 4`): `limb_bits = 17`, `sigma = 2^18`, `R_2 <= 1.067 < 2`;
/// - Production `m = 4,096` (`d = 64, n = 64`): `limb_bits = 18`, `sigma = 2^19 = 524,288`,
///   `sigma + B_w = 525,312 <= M(32, 4) = 541,200`, `R_2 <= 1.284 < 2`.
pub const K_RENYI_TERM_IVC: usize = 4;

/// Production terminal IVC (`m = 4,096`, `T = 1`, `B_w = 1,024`) Irwin-Hall-4 limb width
/// (`sigma = 2^19 = 524,288`, `R_2 <= 1.284 < 2`, `k = 4` unchanged).
pub const RENYI_TERM_IVC_LIMB_BITS_M4096: u32 = 18;

/// Balanced base-32 digit depth `k_term_sym = 5` under terminal single-prover IVC Renyi-2 blind
/// folding for `Symphony` `L = 16` (`T_blind = 1`, `m = 256`, `B_w = 12,032`, `sigma_term = 2^22`,
/// `4,206,336 <= M(32, 5) = 17,318,416`).
pub const K_RENYI_TERM_SYMPHONY: usize = 5;

/// Balanced base-32 digit depth `k_renyi = 5` under single-coordinate Renyi-2 blind folding
/// (`sigma = 2^24`, `B_w = 2^10`, `2^20` draws).
pub const K_RENYI_BLIND: usize = 5;

/// Balanced base-32 digit depth `k_renyi_vec = 6` under full-vector per-round PCD Renyi-2 blind
/// folding (`T = 2^20`, `B_w = 2^10`):
/// - Pedagogical `m = 256` (`d = 64, n = 4`): `limb_bits = 27`, `sigma = 2^28`, `R_2 <= 1.067 < 2`;
/// - Production `m = 5,760` (`d = 64, n = 90`): `limb_bits = 28`, `sigma = 2^29 = 536,870,912`,
///   `sigma + B_w = 536,871,936 <= M(32, 6) = 554,189,328`, `R_2 <= 1.421 < 2`.
pub const K_RENYI_VEC_256: usize = 6;

/// Alias for per-round PCD `k = 6` balanced base-32 digit depth.
pub const K_RENYI_PCD_K6: usize = 6;

/// Production per-round PCD `k = 6` (`m = 5,760`, `T = 2^20`, `B_w = 1,024`) Irwin-Hall-4 limb
/// width (`sigma = 2^29 = 536,870,912`, `R_2 <= 1.421 < 2`, `k = 6` unchanged).
pub const RENYI_PCD_K6_LIMB_BITS_M5760: u32 = 28;

/// Production per-round PCD `k = 7` tight-divergence profile (`m = 5,760`, `T = 2^20`, `B_w = 1,024`,
/// `limb_bits = 29`, `sigma = 2^30`, `R_2 <= 1.092 < 2`).
pub const K_RENYI_PCD_K7: usize = 7;

/// Production per-round PCD `k = 7` (`m = 5,760`, `T = 2^20`, `B_w = 1,024`) Irwin-Hall-4 limb
/// width (`sigma = 2^30 = 1,073,741,824`, `R_2 <= 1.092 < 2`).
pub const RENYI_PCD_K7_LIMB_BITS_M5760: u32 = 29;

/// Balanced base-32 digit depth `k_renyi_sym = 7` under `Symphony` `L = 16` full-vector
/// (`m = 256`, `B_w = 12,032`) joint per-round PCD Renyi-2 blind folding (`sigma_vec = 2^32`, `2^20` rounds).
pub const K_RENYI_VEC_SYMPHONY: usize = 7;

/// Minimal balanced base-32 digit depth `k_stat = 28` under 128-bit statistical HVZK flooding (`sigma >= 2^138`).
pub const K_STAT_BLIND: usize = 28;
