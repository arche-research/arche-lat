// Copyright (c) 2026 Stella Tingjin Dong.
// Dual-licensed under Apache-2.0 OR MIT.

#![no_std]
#![forbid(unsafe_code)]

//! `arche-lat-core` v1.0.0: Pure-integer `#![no_std]` reference prover/verifier engine for
//! cyclotomic lattice folding (`Z[X]/(X^d + 1)` and `(Z/qZ)[X]/(X^d + 1)`), bit-free monomial-table
//! range extraction, tight 128-bit challenge sets (`C_{64, 47}` and `C_{128, 31}`), Renyi-2
//! blind folding (`k = 5` vs. statistical flooding `k = 28`), and the `Northstar` univariate
//! negacyclic Coefficient <-> NTT sumcheck bridge over KoalaBear extension fields.

pub mod challenges;
pub mod folding;
pub mod monomial;
pub mod northstar;
pub mod ring;

/// The 31-bit KoalaBear NTT prime `p = 2^31 - 2^24 + 1 = 2,130,706,433`.
pub const KOALABEAR_P: u64 = 2_130_706_433;

/// Canonical KoalaBear primitive 128-th root of unity (`ZETA64^64 == -1 mod p`).
pub const KOALABEAR_ZETA64: u64 = 1_193_348_199;

/// Primitive 128-th root of unity in `Z/pZ` witnessing the weight-4 binary challenge collision
/// `(X^7 + X^11 + X^26 + X^31) - (1 + X^3 + X^10 + X^18)` in `ArcheLat.CycMod`.
pub const KOALABEAR_COLLISION_ZETA64: u64 = 699_882_112;

/// Partial-splitting modulus `q = 193 = 3 * 64 + 1` where `X^64 + 1` splits into 32 irreducible
/// quadratics and every nonzero linear challenge `c_0 + c_1 X` is invertible.
pub const PARTIAL_SPLIT_Q193: u64 = 193;

/// Primary cyclotomic ring dimension `d = 64` (`LatticeFold+` Sec. 5.3 baseline & `C_{64, 47}`).
pub const D64: usize = 64;

/// Extended power-of-two cyclotomic ring dimension `d = 128` (`C_{128, 31}`).
pub const D128: usize = 128;

/// Balanced decomposition radix `b = 32` (`digits in [-16, 16]`).
pub const B_RADIX: u128 = 32;

/// Balanced base-32 digit depth `k_renyi = 5` under Renyi-2 blind folding (`sigma = 2^24`).
pub const K_RENYI_BLIND: usize = 5;

/// Minimal balanced base-32 digit depth `k_stat = 28` under 128-bit statistical flooding (`sigma >= 2^138`).
pub const K_STAT_BLIND: usize = 28;
