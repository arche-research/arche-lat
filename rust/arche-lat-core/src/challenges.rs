// Copyright (c) 2026 Stella Tingjin Dong.
// Dual-licensed under Apache-2.0 OR MIT.

//! Zero-dependency `#![no_std]` NIST FIPS 202 `SHAKE256` (`Keccak-f[1600]`) transcript XOF and
//! exact uniform challenge samplers/validators for:
//! - `C_{64, 47} = {c in Z[X]/(X^64 + 1) : ||c||_inf <= 2, ||c||_1 <= 47}` (`> 2^128` elements,
//!   exact dynamic-programming 192-bit rank/unrank sampler),
//! - `C_{128, 31} = {c in Z[X]/(X^128 + 1) : ||c||_inf <= 1, ||c||_1 == 31}` (`> 2^129` elements,
//!   exact FIPS-204-style `SampleInBall` sampler), and
//! - `S_bar = {-1, 0, 1, 2}^64` (`LatticeFold+` Sec. 5.3 `2^128` baseline).

use crate::ring::CycPoly;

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
#[derive(Clone)]
pub struct Shake256Xof {
    state: [u64; 25],
    buf: [u8; SHAKE256_RATE],
    pos: usize,
    finalized: bool,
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
    #[inline]
    pub fn next_u8(&mut self) -> u8 {
        let mut b = [0u8; 1];
        self.squeeze(&mut b);
        b[0]
    }

    /// Squeezes a little-endian `u64`.
    #[inline]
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
/// exact DP cardinality and rank/unrank sampling of `C_{64, 47}`, and 139-bit statistical
/// flooding masks in `folding.rs`.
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

    /// Divides by a small `u64` radix (`b >= 2`), returning `(quotient, remainder)`.
    pub const fn div_rem_u64(self, d: u64) -> (Self, u64) {
        assert!(d > 0, "division by zero");
        let d128 = d as u128;
        let mut rem = 0u128;
        let mut q = [0u64; 3];
        let mut i = 3;
        while i > 0 {
            i -= 1;
            let cur = (rem << 64) | (self.limbs[i] as u128);
            q[i] = (cur / d128) as u64;
            rem = cur % d128;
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

/// Compile-time exact DP cardinality table for `C_{64, 47}`:
/// `C64_47_DP[k][rem]` = number of completions in `{-2, -1, 0, 1, 2}^k` with `l_1 <= rem`.
const fn build_c64_47_dp() -> [[U192; 48]; 65] {
    let mut dp = [[U192::ZERO; 48]; 65];
    let mut r = 0usize;
    while r <= 47 {
        dp[0][r] = U192::ONE;
        r += 1;
    }

    let costs: [usize; 5] = [2, 1, 0, 1, 2];
    let mut k = 1usize;
    while k <= 64 {
        let mut rem = 0usize;
        while rem <= 47 {
            let mut sum = U192::ZERO;
            let mut c_idx = 0usize;
            while c_idx < 5 {
                let cost = costs[c_idx];
                if cost <= rem {
                    sum = sum.add(dp[k - 1][rem - cost]);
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

const C64_47_DP: [[U192; 48]; 65] = build_c64_47_dp();

/// Exact integer cardinality `|C_{64, 47}|` (> `2^128`) matching `ArcheLat.Bounds.C64_47.card`.
pub const fn exact_card_c64_47() -> U192 {
    C64_47_DP[64][47]
}

/// Validator for `C_{64, 47} = {c in CycPoly 64 : linfNorm c <= 2 and l1Norm c <= 47}`,
/// matching `ArcheLat.Bounds.mem_C64_47`.
#[inline]
pub const fn is_valid_c64_47(c: &CycPoly<64>) -> bool {
    c.linf_norm() <= 2 && c.l1_norm() <= 47
}

/// Validator for `C_{128, 31} = {c in CycPoly 128 : linfNorm c <= 1 and l1Norm c == 31}`,
/// matching `ArcheLat.Bounds.mem_C128_31`.
#[inline]
pub const fn is_valid_c128_31(c: &CycPoly<128>) -> bool {
    c.linf_norm() <= 1 && c.l1_norm() == 31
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

/// Deterministic, mathematically uniform sampler over `C_{64, 47}` driven by `SHAKE256`.
/// Draws a uniform rank in `[0, |C_{64, 47}|)` via masked 192-bit rejection (acceptance `> 50%`)
/// and unranks deterministically in `64` steps using `C64_47_DP`.
pub fn sample_c64_47(seed: &[u8]) -> CycPoly<64> {
    let mut xof = Shake256Xof::new();
    xof.absorb(b"ARCHE-LAT-v1-C64-47:");
    xof.absorb(seed);
    xof.finalize();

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

    let mut rank = loop {
        let cand = U192 {
            limbs: [xof.next_u64(), xof.next_u64(), xof.next_u64() & mask_hi],
        };
        if cand.lt(&total) {
            break cand;
        }
    };

    let values: [i128; 5] = [-2, -1, 0, 1, 2];
    let costs: [usize; 5] = [2, 1, 0, 1, 2];

    let mut coeffs = [0i128; 64];
    let mut rem = 47usize;
    let mut i = 0usize;
    while i < 64 {
        let rem_coords = 63 - i;
        let mut idx = 0usize;
        while idx < 5 {
            let cost = costs[idx];
            if cost <= rem {
                let branch_card = C64_47_DP[rem_coords][rem - cost];
                if rank.lt(&branch_card) {
                    coeffs[i] = values[idx];
                    rem -= cost;
                    break;
                } else {
                    rank = rank.sub(branch_card);
                }
            }
            idx += 1;
        }
        i += 1;
    }

    CycPoly { coeffs }
}

/// Deterministic, mathematically uniform sampler over `C_{128, 31}` (`d = 128`, weight `w = 31`
/// sparse ternary) driven by `SHAKE256` using the exact `SampleInBall` permutation-and-sign
/// bijection (`|C_{128, 31}| = C(128, 31) * 2^31 > 2^129`).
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
        // i is in 97..=127, so masking to 7 bits gives [0, 127] with >= 76.5% single-byte acceptance.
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
