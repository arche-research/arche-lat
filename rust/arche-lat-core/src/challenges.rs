// Copyright (c) 2026 Stella Tingjin Dong.
// Dual-licensed under Apache-2.0 OR MIT.

//! Zero-dependency `#![no_std]` NIST FIPS 202 `SHAKE256` (`Keccak-f[1600]`) transcript XOF and
//! exact uniform challenge samplers/validators for:
//! - `C_{64, 47} = {c in Z[X]/(X^64 + 1) : ||c||_inf <= 2, ||c||_1 <= 47}` (`> 2^128` elements,
//!   exact dynamic-programming rank/unrank bijection backed by a slimmed 48.0 KiB `u128` table
//!   or 0 KiB `.rodata` streaming DP under `--features compact-dp`),
//! - `C_{64, 47}^{spec} = {c in C_{64, 47} : ||(c * conj(c))^4||_1 <= 20^8}` (`> 2^128` elements,
//!   public zero-bias Gelfand spectral filter certifying `||c||_op <= 20`),
//! - `C_{128, 31} = {c in Z[X]/(X^128 + 1) : ||c||_inf <= 1, ||c||_1 == 31}` (`> 2^129` elements,
//!   exact 7-bit Fisher-Yates `SampleInBall` sampler), and
//! - `S_bar = {-1, 0, 1, 2}^64` (`LatticeFold+` Sec. 5.3 `2^128` baseline).

use core::hint::black_box;
use core::sync::atomic::{compiler_fence, Ordering};

use crate::ring::CycPoly;
use crate::GELFAND_R2_L1_MAX;

/// Constant-time compiler-barrier zeroization of a mutable `u64` slice under
/// `#![forbid(unsafe_code)]`.
#[inline(never)]
pub fn scrub_slice_u64(buf: &mut [u64]) {
    let mut i = 0;
    while i < buf.len() {
        buf[i] = black_box(0u64);
        i += 1;
    }
    compiler_fence(Ordering::SeqCst);
    black_box(buf);
}

/// Constant-time compiler-barrier zeroization of a mutable `u8` slice under
/// `#![forbid(unsafe_code)]`.
#[inline(never)]
pub fn scrub_slice_u8(buf: &mut [u8]) {
    let mut i = 0;
    while i < buf.len() {
        buf[i] = black_box(0u8);
        i += 1;
    }
    compiler_fence(Ordering::SeqCst);
    black_box(buf);
}

/// Standard 24 round constants for `Keccak-f[1600]` (NIST FIPS 202 Table 2).
const KECCAK_RC: [u64; 24] = [
    0x0000_0000_0000_0001,
    0x0000_0000_0000_8082,
    0x8000_0000_0000_808a,
    0x8000_0000_8000_8000,
    0x0000_0000_0000_808b,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8009,
    0x0000_0000_0000_008a,
    0x0000_0000_0000_0088,
    0x0000_0000_8000_8009,
    0x0000_0000_8000_000a,
    0x0000_0000_8000_808b,
    0x8000_0000_0000_008b,
    0x8000_0000_0000_8089,
    0x8000_0000_0000_8003,
    0x8000_0000_0000_8002,
    0x8000_0000_0000_0080,
    0x0000_0000_0000_800a,
    0x8000_0000_8000_000a,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8080,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8008,
];

const SHAKE256_RATE: usize = 136;

/// In-place `Keccak-f[1600]` 24-round permutation (NIST FIPS 202 Section 3.3).
pub fn keccak_f1600(state: &mut [u64; 25]) {
    let mut round = 0;
    while round < 24 {
        // 1. Theta
        let mut c = [0u64; 5];
        let mut x = 0;
        while x < 5 {
            c[x] = state[x] ^ state[x + 5] ^ state[x + 10] ^ state[x + 15] ^ state[x + 20];
            x += 1;
        }
        let mut d = [0u64; 5];
        x = 0;
        while x < 5 {
            d[x] = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
            x += 1;
        }
        let mut y = 0;
        while y < 5 {
            x = 0;
            while x < 5 {
                state[x + 5 * y] ^= d[x];
                x += 1;
            }
            y += 1;
        }

        // 2. Rho + Pi
        let mut px = 1usize;
        let mut py = 0usize;
        let mut current = state[1];
        let mut t = 0usize;
        while t < 24 {
            let nx = py;
            let ny = (2 * px + 3 * py) % 5;
            let rot = (((t + 1) * (t + 2)) / 2) % 64;
            let tmp = state[nx + 5 * ny];
            state[nx + 5 * ny] = current.rotate_left(rot as u32);
            current = tmp;
            px = nx;
            py = ny;
            t += 1;
        }

        // 3. Chi
        y = 0;
        while y < 5 {
            let row = [
                state[5 * y],
                state[5 * y + 1],
                state[5 * y + 2],
                state[5 * y + 3],
                state[5 * y + 4],
            ];
            x = 0;
            while x < 5 {
                state[x + 5 * y] = row[x] ^ ((!row[(x + 1) % 5]) & row[(x + 2) % 5]);
                x += 1;
            }
            y += 1;
        }

        // 4. Iota
        state[0] ^= KECCAK_RC[round];
        round += 1;
    }
}

/// Self-contained `#![no_std]` `SHAKE256` extendable-output sponge (NIST FIPS 202 Section 6.2).
/// Scrubs internal `state` and `buf` automatically on `Drop`.
#[derive(Clone)]
pub struct Shake256Xof {
    state: [u64; 25],
    buf: [u8; SHAKE256_RATE],
    pos: usize,
    finalized: bool,
}

impl Drop for Shake256Xof {
    fn drop(&mut self) {
        scrub_slice_u64(&mut self.state);
        scrub_slice_u8(&mut self.buf);
        self.pos = black_box(0);
        self.finalized = black_box(false);
    }
}

impl Shake256Xof {
    /// Creates an empty `SHAKE256` sponge.
    pub const fn new() -> Self {
        Self {
            state: [0u64; 25],
            buf: [0u8; SHAKE256_RATE],
            pos: 0,
            finalized: false,
        }
    }

    /// Absorbs arbitrary bytes into the `SHAKE256` sponge before squeezing.
    #[inline(never)]
    pub fn absorb(&mut self, data: &[u8]) {
        assert!(!self.finalized, "cannot absorb after finalize");
        let mut idx = 0;
        while idx < data.len() {
            self.buf[self.pos] ^= data[idx];
            self.pos += 1;
            if self.pos == SHAKE256_RATE {
                self.xor_buf_into_state();
                keccak_f1600(&mut self.state);
                self.buf = [0u8; SHAKE256_RATE];
                self.pos = 0;
            }
            idx += 1;
        }
    }

    /// Finalizes `SHAKE256` absorption with `0x1F` domain separation and `0x80` multi-rate padding.
    #[inline(never)]
    pub fn finalize(&mut self) {
        if self.finalized {
            return;
        }
        self.buf[self.pos] ^= 0x1F;
        self.buf[SHAKE256_RATE - 1] ^= 0x80;
        self.xor_buf_into_state();
        keccak_f1600(&mut self.state);
        self.export_state_to_buf();
        self.pos = 0;
        self.finalized = true;
    }

    /// Squeezes deterministic pseudorandom bytes into `out`.
    #[inline(never)]
    pub fn squeeze(&mut self, out: &mut [u8]) {
        if !self.finalized {
            self.finalize();
        }
        let mut idx = 0;
        while idx < out.len() {
            if self.pos == SHAKE256_RATE {
                keccak_f1600(&mut self.state);
                self.export_state_to_buf();
                self.pos = 0;
            }
            out[idx] = self.buf[self.pos];
            self.pos += 1;
            idx += 1;
        }
    }

    /// Squeezes a single byte.
    #[inline(never)]
    pub fn next_u8(&mut self) -> u8 {
        let mut b = [0u8; 1];
        self.squeeze(&mut b);
        b[0]
    }

    /// Squeezes a little-endian `u64`.
    #[inline(never)]
    pub fn next_u64(&mut self) -> u64 {
        let mut b = [0u8; 8];
        self.squeeze(&mut b);
        u64::from_le_bytes(b)
    }

    fn xor_buf_into_state(&mut self) {
        let mut lane = 0;
        while lane < SHAKE256_RATE / 8 {
            let off = lane * 8;
            let word = u64::from_le_bytes([
                self.buf[off],
                self.buf[off + 1],
                self.buf[off + 2],
                self.buf[off + 3],
                self.buf[off + 4],
                self.buf[off + 5],
                self.buf[off + 6],
                self.buf[off + 7],
            ]);
            self.state[lane] ^= word;
            lane += 1;
        }
    }

    fn export_state_to_buf(&mut self) {
        let mut lane = 0;
        while lane < SHAKE256_RATE / 8 {
            let bytes = self.state[lane].to_le_bytes();
            let off = lane * 8;
            let mut k = 0;
            while k < 8 {
                self.buf[off + k] = bytes[k];
                k += 1;
            }
            lane += 1;
        }
    }
}

impl Default for Shake256Xof {
    fn default() -> Self {
        Self::new()
    }
}

/// Exact 192-bit unsigned integer (`limbs[0] + 2^64 * limbs[1] + 2^128 * limbs[2]`) used for
/// exact DP cardinality (`|C_{64, 47}| > 2^128`), rank/unrank sampling of `C_{64, 47}`, and
/// 138-bit statistical-flooding masks in `folding.rs`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct U192 {
    pub limbs: [u64; 3],
}

impl U192 {
    pub const ZERO: Self = Self { limbs: [0, 0, 0] };
    pub const ONE: Self = Self { limbs: [1, 0, 0] };

    #[inline]
    pub const fn from_u128(v: u128) -> Self {
        Self {
            limbs: [v as u64, (v >> 64) as u64, 0],
        }
    }

    #[inline]
    pub const fn as_u128(self) -> Option<u128> {
        if self.limbs[2] == 0 {
            Some((self.limbs[0] as u128) | ((self.limbs[1] as u128) << 64))
        } else {
            None
        }
    }

    #[inline]
    pub const fn two_pow_128() -> Self {
        Self { limbs: [0, 0, 1] }
    }

    #[inline]
    pub const fn add(self, rhs: Self) -> Self {
        let (l0, c0) = self.limbs[0].overflowing_add(rhs.limbs[0]);
        let (t1, c1a) = self.limbs[1].overflowing_add(rhs.limbs[1]);
        let (l1, c1b) = t1.overflowing_add(c0 as u64);
        let c1 = c1a || c1b;
        let (t2, c2a) = self.limbs[2].overflowing_add(rhs.limbs[2]);
        let (l2, c2b) = t2.overflowing_add(c1 as u64);
        assert!(!(c2a || c2b), "U192::add overflow");
        Self {
            limbs: [l0, l1, l2],
        }
    }

    #[inline]
    pub const fn sub(self, rhs: Self) -> Self {
        let (l0, b0) = self.limbs[0].overflowing_sub(rhs.limbs[0]);
        let (t1, b1a) = self.limbs[1].overflowing_sub(rhs.limbs[1]);
        let (l1, b1b) = t1.overflowing_sub(b0 as u64);
        let b1 = b1a || b1b;
        let (t2, b2a) = self.limbs[2].overflowing_sub(rhs.limbs[2]);
        let (l2, b2b) = t2.overflowing_sub(b1 as u64);
        assert!(!(b2a || b2b), "U192::sub underflow");
        Self {
            limbs: [l0, l1, l2],
        }
    }

    #[inline]
    pub const fn lt(&self, rhs: &Self) -> bool {
        if self.limbs[2] != rhs.limbs[2] {
            return self.limbs[2] < rhs.limbs[2];
        }
        if self.limbs[1] != rhs.limbs[1] {
            return self.limbs[1] < rhs.limbs[1];
        }
        self.limbs[0] < rhs.limbs[0]
    }

    #[inline]
    pub const fn le(&self, rhs: &Self) -> bool {
        !rhs.lt(self)
    }

    #[inline]
    pub const fn lt_u128(&self, rhs: u128) -> bool {
        if self.limbs[2] != 0 {
            return false;
        }
        let lo = (self.limbs[0] as u128) | ((self.limbs[1] as u128) << 64);
        lo < rhs
    }

    /// Divides by a public `u64` radix (`d >= 1`) via fixed 192-bit shift-subtract reduction
    /// (emitting zero hardware `udiv` and zero `__udivti3` calls), returning `(quotient, remainder)`.
    pub const fn div_rem_u64(self, d: u64) -> (Self, u64) {
        assert!(d > 0, "division by zero");
        let d128 = d as u128;
        let mut rem = 0u128;
        let mut q = [0u64; 3];
        let mut limb_idx = 3usize;
        while limb_idx > 0 {
            limb_idx -= 1;
            let word = self.limbs[limb_idx];
            let mut q_word = 0u64;
            let mut bit = 64usize;
            while bit > 0 {
                bit -= 1;
                let in_bit = ((word >> bit) & 1) as u128;
                rem = (rem << 1) | in_bit;
                if rem >= d128 {
                    rem -= d128;
                    q_word |= 1u64 << bit;
                }
            }
            q[limb_idx] = q_word;
        }
        (Self { limbs: q }, rem as u64)
    }

    /// Multiplies by a small `u64` factor (`m`).
    pub const fn mul_u64(self, m: u64) -> Self {
        let m128 = m as u128;
        let p0 = (self.limbs[0] as u128) * m128;
        let l0 = p0 as u64;
        let c0 = p0 >> 64;

        let p1 = (self.limbs[1] as u128) * m128 + c0;
        let l1 = p1 as u64;
        let c1 = p1 >> 64;

        let p2 = (self.limbs[2] as u128) * m128 + c1;
        assert!(p2 <= (u64::MAX as u128), "U192::mul_u64 overflow");
        let l2 = p2 as u64;

        Self {
            limbs: [l0, l1, l2],
        }
    }
}

const C64_47_VALUES: [i128; 5] = [-2, -1, 0, 1, 2];
const C64_47_COSTS: [usize; 5] = [2, 1, 0, 1, 2];

/// Builds rows `0..64` of the exact DP table in native `u128` (`64 * 48 * 16 = 49,152 B = 48.0 KiB`,
/// since `max_{k <= 63, r <= 47} dp[k][r] = dp[63][47] = 1.69965e38 < 2^128`), saving `34.4%` of
/// `.rodata` vs. `[[U192; 48]; 65]` (`74,880 B`).
#[cfg(not(feature = "compact-dp"))]
const fn build_c64_47_dp_u128() -> [[u128; 48]; 64] {
    let mut dp = [[0u128; 48]; 64];
    let mut r = 0usize;
    while r <= 47 {
        dp[0][r] = 1u128;
        r += 1;
    }

    let mut k = 1usize;
    while k <= 63 {
        let mut rem = 0usize;
        while rem <= 47 {
            let mut sum = 0u128;
            let mut c_idx = 0usize;
            while c_idx < 5 {
                let cost = C64_47_COSTS[c_idx];
                if cost <= rem {
                    sum = sum
                        .checked_add(dp[k - 1][rem - cost])
                        .expect("dp[0..=63] fits in u128");
                }
                c_idx += 1;
            }
            dp[k][rem] = sum;
            rem += 1;
        }
        k += 1;
    }
    dp
}

/// Computes `|C_{64, 47}| = 383,160,625,793,024,273,005,785,178,638,513,741,569` at compile time
/// using a 2-row rolling `u128` state (`0 B` static DP table footprint when `compact-dp` is active).
const fn compute_card_c64_47_const() -> U192 {
    let mut row = [1u128; 48];
    let mut k = 1usize;
    while k <= 63 {
        let mut next = [0u128; 48];
        let mut rem = 0usize;
        while rem <= 47 {
            let mut sum = 0u128;
            let mut c_idx = 0usize;
            while c_idx < 5 {
                let cost = C64_47_COSTS[c_idx];
                if cost <= rem {
                    sum += row[rem - cost];
                }
                c_idx += 1;
            }
            next[rem] = sum;
            rem += 1;
        }
        row = next;
        k += 1;
    }
    U192::from_u128(row[45])
        .add(U192::from_u128(row[46]))
        .add(U192::from_u128(row[47]))
        .add(U192::from_u128(row[46]))
        .add(U192::from_u128(row[45]))
}

#[cfg(not(feature = "compact-dp"))]
const C64_47_DP_U128: [[u128; 48]; 64] = build_c64_47_dp_u128();

const CARD_C64_47: U192 = compute_card_c64_47_const();

/// Exact integer cardinality `|C_{64, 47}|` (`> 2^128`) matching `ArcheLat.Bounds.C64_47.card`
/// and `ArcheLat.Bounds.dpTable 64 47`.
#[inline]
pub const fn exact_card_c64_47() -> U192 {
    CARD_C64_47
}

/// Computes row `target_k` (`0 <= target_k <= 63`) of the `C_{64, 47}` DP table on a tiny
/// `48 * 16 = 768 B` stack array (`0 B` static `.rodata`), supporting constrained MCU targets.
#[inline]
fn compute_dp_row_streaming(target_k: usize) -> [u128; 48] {
    debug_assert!(target_k <= 63);
    let mut row = [1u128; 48];
    let mut k = 1usize;
    while k <= target_k {
        let mut next = [0u128; 48];
        let mut rem = 0usize;
        while rem <= 47 {
            let mut sum = 0u128;
            let mut c_idx = 0usize;
            while c_idx < 5 {
                let cost = C64_47_COSTS[c_idx];
                if cost <= rem {
                    sum += row[rem - cost];
                }
                c_idx += 1;
            }
            next[rem] = sum;
            rem += 1;
        }
        row = next;
        k += 1;
    }
    row
}

/// Zero-`.rodata` streaming lexicographic unranker `[0, |C_{64, 47}|) -> C_{64, 47}` using only
/// a `768 B` local stack row buffer (`compact-dp` mode). Bit-for-bit identical to `unrank_c64_47`.
pub fn unrank_c64_47_streaming(mut rank: U192) -> CycPoly<64> {
    assert!(rank.lt(&CARD_C64_47), "rank out of range for C_{{64, 47}}");
    let mut coeffs = [0i128; 64];
    let mut rem = 47usize;
    let mut i = 0usize;
    while i < 64 {
        let rem_coords = 63 - i;
        let row = compute_dp_row_streaming(rem_coords);
        let mut idx = 0usize;
        while idx < 5 {
            let cost = C64_47_COSTS[idx];
            if cost <= rem {
                let branch_card = row[rem - cost];
                if rank.lt_u128(branch_card) {
                    coeffs[i] = C64_47_VALUES[idx];
                    rem -= cost;
                    break;
                } else {
                    rank = rank.sub(U192::from_u128(branch_card));
                }
            }
            idx += 1;
        }
        i += 1;
    }
    CycPoly { coeffs }
}

/// Exact lexicographic unranker `[0, |C_{64, 47}|) -> C_{64, 47}` matching
/// `ArcheLat.Bounds.unrankC64_47` bit-for-bit. Uses the 48.0 KiB `u128` DP table by default,
/// or the 0 KiB `.rodata` streaming unranker when compiled with `--features compact-dp`.
pub fn unrank_c64_47(rank: U192) -> CycPoly<64> {
    assert!(rank.lt(&CARD_C64_47), "rank out of range for C_{{64, 47}}");
    #[cfg(feature = "compact-dp")]
    {
        unrank_c64_47_streaming(rank)
    }
    #[cfg(not(feature = "compact-dp"))]
    {
        let mut rank = rank;
        let mut coeffs = [0i128; 64];
        let mut rem = 47usize;
        let mut i = 0usize;
        while i < 64 {
            let rem_coords = 63 - i;
            let row = &C64_47_DP_U128[rem_coords];
            let mut idx = 0usize;
            while idx < 5 {
                let cost = C64_47_COSTS[idx];
                if cost <= rem {
                    let branch_card = row[rem - cost];
                    if rank.lt_u128(branch_card) {
                        coeffs[i] = C64_47_VALUES[idx];
                        rem -= cost;
                        break;
                    } else {
                        rank = rank.sub(U192::from_u128(branch_card));
                    }
                }
                idx += 1;
            }
            i += 1;
        }
        CycPoly { coeffs }
    }
}

/// Exact lexicographic inverse ranker `C_{64, 47} -> [0, |C_{64, 47}|)` matching
/// `ArcheLat.Bounds.rankC64_47` (`rank_c64_47(unrank_c64_47(r)) == Some(r)`).
/// Under `--features compact-dp`, streams one 768 B DP row at a time via
/// `compute_dp_row_streaming` (avoiding the 48.0 KiB stack allocation).
pub fn rank_c64_47(c: &CycPoly<64>) -> Option<U192> {
    if !is_valid_c64_47(c) {
        return None;
    }

    let mut rank = U192::ZERO;
    let mut rem = 47usize;
    let mut i = 0usize;
    while i < 64 {
        let v = c.coeffs[i];
        let rem_coords = 63 - i;
        #[cfg(not(feature = "compact-dp"))]
        let row: &[u128; 48] = &C64_47_DP_U128[rem_coords];
        #[cfg(feature = "compact-dp")]
        let row_buf = compute_dp_row_streaming(rem_coords);
        #[cfg(feature = "compact-dp")]
        let row: &[u128; 48] = &row_buf;

        let mut idx = 0usize;
        while idx < 5 {
            let cand_v = C64_47_VALUES[idx];
            let cost = C64_47_COSTS[idx];
            if cand_v == v {
                if cost > rem {
                    return None;
                }
                rem -= cost;
                break;
            } else if cost <= rem {
                rank = rank.add(U192::from_u128(row[rem - cost]));
            }
            idx += 1;
        }
        i += 1;
    }
    Some(rank)
}

/// Total, non-panicking validator for `C_{64, 47} = {c in CycPoly 64 : linfNorm c <= 2 and l1Norm c <= 47}`,
/// matching `ArcheLat.Bounds.mem_C64_47`.
#[inline]
pub const fn is_valid_c64_47(c: &CycPoly<64>) -> bool {
    if c.linf_norm_const() > 2 {
        return false;
    }
    match c.l1_norm_checked() {
        Some(l1) => l1 <= 47,
        None => false,
    }
}

/// Total, non-panicking validator for the spectral-filtered challenge set
/// `C_{64, 47}^{spec} = {c in C_{64, 47} : ||(c * conj(c))^4||_1 <= 20^8 = 25,600,000,000}`,
/// certifying `||c * w||_2 <= 20 * ||w||_2` for every `w in R_64` via the pure-integer iterated
/// Gelfand theorem (`ArcheLat.CycPoly.negacyclicMul_l2NormSq_pow_le_iterConjSq`) while retaining
/// `> 90.3%` acceptance (`|C_{64, 47}^{spec}| > 2^128`).
#[inline]
pub fn is_valid_c64_47_spectral(c: &CycPoly<64>) -> bool {
    if !is_valid_c64_47(c) {
        return false;
    }
    match c.gelfand_gram_pow_l1_checked(2) {
        Some(norm) => norm <= GELFAND_R2_L1_MAX,
        None => false,
    }
}

/// Total, non-panicking validator for `C_{128, 31} = {c in CycPoly 128 : linfNorm c <= 1 and l1Norm c == 31}`,
/// matching `ArcheLat.Bounds.mem_C128_31`.
#[inline]
pub const fn is_valid_c128_31(c: &CycPoly<128>) -> bool {
    if c.linf_norm_const() > 1 {
        return false;
    }
    match c.l1_norm_checked() {
        Some(l1) => l1 == 31,
        None => false,
    }
}

/// Validator for `LatticeFold+` Sec. 5.3 baseline `S_bar = {-1, 0, 1, 2}^64`,
/// matching `ArcheLat.Bounds.latticeFoldPlusAsymFinset64`.
pub const fn is_valid_lf_plus_sbar(c: &CycPoly<64>) -> bool {
    let mut i = 0;
    while i < 64 {
        let v = c.coeffs[i];
        if v < -1 || v > 2 {
            return false;
        }
        i += 1;
    }
    true
}

#[inline]
fn draw_uniform_rank_c64_47(xof: &mut Shake256Xof) -> U192 {
    let total = exact_card_c64_47();
    let hi_max = total.limbs[2];
    let mask_hi = if hi_max == 0 {
        0u64
    } else {
        let lz = hi_max.leading_zeros();
        if lz == 0 {
            u64::MAX
        } else {
            (1u64 << (64 - lz)) - 1
        }
    };

    loop {
        let cand = U192 {
            limbs: [xof.next_u64(), xof.next_u64(), xof.next_u64() & mask_hi],
        };
        if cand.lt(&total) {
            return cand;
        }
    }
}

/// Deterministic, mathematically uniform sampler over `C_{64, 47}` driven by `SHAKE256`.
/// Draws a uniform rank in `[0, |C_{64, 47}|)` via masked 192-bit rejection (acceptance `> 50%`)
/// and unranks deterministically in `64` steps via `unrank_c64_47`.
pub fn sample_c64_47(seed: &[u8]) -> CycPoly<64> {
    let mut xof = Shake256Xof::new();
    xof.absorb(b"ARCHE-LAT-v1-C64-47:");
    xof.absorb(seed);
    xof.finalize();

    let rank = draw_uniform_rank_c64_47(&mut xof);
    unrank_c64_47(rank)
}

/// Deterministic, zero-bias uniform sampler over `C_{64, 47}^{spec}` (`||c||_op <= 20`,
/// `|C_{64, 47}^{spec}| > 2^128`) driven entirely by the public Fiat-Shamir `SHAKE256` transcript
/// (zero secret-witness dependence). Returns `(challenge, attempts)` with expected `~1.11` draws.
pub fn sample_c64_47_spectral(seed: &[u8]) -> (CycPoly<64>, u32) {
    let mut xof = Shake256Xof::new();
    xof.absorb(b"ARCHE-LAT-v1-C64-47-SPEC20:");
    xof.absorb(seed);
    xof.finalize();

    let mut attempts = 0u32;
    loop {
        attempts += 1;
        let rank = draw_uniform_rank_c64_47(&mut xof);
        let cand = unrank_c64_47(rank);
        if cand.gelfand_gram_pow_l1(2) <= GELFAND_R2_L1_MAX {
            return (cand, attempts);
        }
    }
}

/// Deterministic, mathematically uniform sampler over `C_{128, 31}` (`d = 128`, weight `w = 31`
/// sparse ternary) driven by `SHAKE256` using the exact 7-bit (`& 0x7F`) Fisher-Yates
/// `SampleInBall` permutation-and-sign bijection (`|C_{128, 31}| = C(128, 31) * 2^31 > 2^129`).
pub fn sample_c128_31(seed: &[u8]) -> CycPoly<128> {
    let mut xof = Shake256Xof::new();
    xof.absorb(b"ARCHE-LAT-v1-C128-31:");
    xof.absorb(seed);
    xof.finalize();

    let mut sign_bytes = [0u8; 4];
    xof.squeeze(&mut sign_bytes);
    let signs = u32::from_le_bytes(sign_bytes);

    let mut coeffs = [0i128; 128];
    let mut i = 128 - 31;
    while i < 128 {
        let j = loop {
            let b = (xof.next_u8() & 0x7F) as usize;
            if b <= i {
                break b;
            }
        };
        coeffs[i] = coeffs[j];
        let sign_bit = ((signs >> (i - (128 - 31))) & 1) == 1;
        coeffs[j] = if sign_bit { -1 } else { 1 };
        i += 1;
    }

    CycPoly { coeffs }
}

/// Deterministic, mathematically uniform sampler over `LatticeFold+` Sec. 5.3 baseline
/// `S_bar = {-1, 0, 1, 2}^64` (`|S_bar| = 4^64 = 2^128`) driven by `SHAKE256`.
pub fn sample_lf_plus_sbar(seed: &[u8]) -> CycPoly<64> {
    let mut xof = Shake256Xof::new();
    xof.absorb(b"ARCHE-LAT-v1-LFPLUS-SBAR:");
    xof.absorb(seed);
    xof.finalize();

    let mut buf = [0u8; 16];
    xof.squeeze(&mut buf);

    let mut coeffs = [0i128; 64];
    let mut byte_idx = 0usize;
    while byte_idx < 16 {
        let b = buf[byte_idx];
        coeffs[4 * byte_idx] = ((b & 0x03) as i128) - 1;
        coeffs[4 * byte_idx + 1] = (((b >> 2) & 0x03) as i128) - 1;
        coeffs[4 * byte_idx + 2] = (((b >> 4) & 0x03) as i128) - 1;
        coeffs[4 * byte_idx + 3] = (((b >> 6) & 0x03) as i128) - 1;
        byte_idx += 1;
    }

    CycPoly { coeffs }
}
