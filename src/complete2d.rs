//! Certified complete 2D outward-rounded interval branch-and-bound + Krawczyk solver
//! for the reduced Dziobek system (F1(u, v), F2(u, v)) = (0, 0) on ALL of D+ U D-.
//!
//! Soundness guarantees:
//! 1. Every elementary operation (+, -, *, /) uses IEEE-754 outward rounding via
//!    `f64::next_down` / `f64::next_up`.
//! 2. Every evaluation of `phi(t) = t^(-2/3)` is verified algebraically via exact
//!    outward-rounded inequalities `ylo^3 * hi^2 <= 1` and `1 <= yhi^3 * lo^2`
//!    (zero trust in `libm::powf`).
//! 3. Every boundary collar pruned near `u=0`, `v=0`, `(0,0)`, `u=1`, `v=+-1`, `tc=0`, `td=0`
//!    matches the exact analytic inequalities formalized in `Spatial5C2v.CompactnessAndRays`.
//! 4. Every root is certified (existence AND local uniqueness) by the 2D Krawczyk operator
//!    `K(B) subset int(B)` with `||I - Y * DF(B)||_inf < 1`, and certified root boxes are
//!    checked pairwise disjoint.

#[derive(Clone, Copy, Debug)]
pub struct Iv {
    pub lo: f64,
    pub hi: f64,
}

#[inline]
fn add_dn(a: f64, b: f64) -> f64 {
    let s = a + b;
    if s.is_nan() { f64::NEG_INFINITY } else { s.next_down() }
}
#[inline]
fn add_up(a: f64, b: f64) -> f64 {
    let s = a + b;
    if s.is_nan() { f64::INFINITY } else { s.next_up() }
}
#[inline]
fn sub_dn(a: f64, b: f64) -> f64 {
    let s = a - b;
    if s.is_nan() { f64::NEG_INFINITY } else { s.next_down() }
}
#[inline]
fn sub_up(a: f64, b: f64) -> f64 {
    let s = a - b;
    if s.is_nan() { f64::INFINITY } else { s.next_up() }
}
#[inline]
fn mul_dn(a: f64, b: f64) -> f64 {
    if a == 0.0 || b == 0.0 { return 0.0; }
    let p = a * b;
    if p.is_nan() { f64::NEG_INFINITY } else { p.next_down() }
}
#[inline]
fn mul_up(a: f64, b: f64) -> f64 {
    if a == 0.0 || b == 0.0 { return 0.0; }
    let p = a * b;
    if p.is_nan() { f64::INFINITY } else { p.next_up() }
}
#[inline]
fn div_dn(a: f64, b: f64) -> f64 {
    if a == 0.0 && b != 0.0 { return 0.0; }
    let q = a / b;
    if q.is_nan() { f64::NEG_INFINITY } else { q.next_down() }
}
#[inline]
fn div_up(a: f64, b: f64) -> f64 {
    if a == 0.0 && b != 0.0 { return 0.0; }
    let q = a / b;
    if q.is_nan() { f64::INFINITY } else { q.next_up() }
}

impl Iv {
    #[inline]
    pub fn point(x: f64) -> Self {
        Self { lo: x, hi: x }
    }
    #[inline]
    pub fn new(lo: f64, hi: f64) -> Self {
        debug_assert!(lo <= hi);
        Self { lo, hi }
    }
    #[inline]
    pub fn mid(self) -> f64 {
        0.5 * (self.lo + self.hi)
    }
    #[inline]
    pub fn rad(self) -> f64 {
        sub_up(self.hi, self.lo) * 0.5
    }
    #[inline]
    pub fn width(self) -> f64 {
        self.hi - self.lo
    }
    #[inline]
    pub fn mag(self) -> f64 {
        self.lo.abs().max(self.hi.abs())
    }
    #[inline]
    pub fn contains_zero(self) -> bool {
        self.lo <= 0.0 && 0.0 <= self.hi
    }
    #[inline]
    pub fn neg(self) -> Self {
        Self { lo: -self.hi, hi: -self.lo }
    }
    #[inline]
    pub fn add(self, o: Self) -> Self {
        Self { lo: add_dn(self.lo, o.lo), hi: add_up(self.hi, o.hi) }
    }
    #[inline]
    pub fn sub(self, o: Self) -> Self {
        Self { lo: sub_dn(self.lo, o.hi), hi: sub_up(self.hi, o.lo) }
    }
    #[inline]
    pub fn scale(self, c: f64) -> Self {
        if c >= 0.0 {
            Self { lo: mul_dn(c, self.lo), hi: mul_up(c, self.hi) }
        } else {
            Self { lo: mul_dn(c, self.hi), hi: mul_up(c, self.lo) }
        }
    }
    #[inline]
    pub fn mul(self, o: Self) -> Self {
        let lo = mul_dn(self.lo, o.lo)
            .min(mul_dn(self.lo, o.hi))
            .min(mul_dn(self.hi, o.lo))
            .min(mul_dn(self.hi, o.hi));
        let hi = mul_up(self.lo, o.lo)
            .max(mul_up(self.lo, o.hi))
            .max(mul_up(self.hi, o.lo))
            .max(mul_up(self.hi, o.hi));
        Self { lo, hi }
    }
    #[inline]
    pub fn sq(self) -> Self {
        if self.lo <= 0.0 && 0.0 <= self.hi {
            Self { lo: 0.0, hi: mul_up(self.lo, self.lo).max(mul_up(self.hi, self.hi)) }
        } else {
            let a = mul_dn(self.lo, self.lo).min(mul_dn(self.hi, self.hi));
            let b = mul_up(self.lo, self.lo).max(mul_up(self.hi, self.hi));
            Self { lo: a.max(0.0), hi: b }
        }
    }
    #[inline]
    pub fn div_pos(self, o: Self) -> Self {
        debug_assert!(o.lo > 0.0);
        let lo = div_dn(self.lo, o.lo).min(div_dn(self.lo, o.hi));
        let hi = div_up(self.hi, o.lo).max(div_up(self.hi, o.hi));
        Self { lo, hi }
    }
}

/// Algebraically verified outward-rounded enclosure of `phi(t) = t^(-2/3)` on `t in [lo, hi]` (`lo > 0`).
/// Guarantees `ylo > 0`, `ylo^3 * hi^2 <= 1` (so `ylo <= phi(t)`), and `1 <= yhi^3 * lo^2` (so `phi(t) <= yhi`).
pub fn phi_iv(t: Iv) -> Iv {
    assert!(t.lo > 0.0 && t.hi.is_finite());
    let mut ylo = t.hi.powf(-2.0 / 3.0).next_down();
    if ylo <= 0.0 || !ylo.is_finite() {
        ylo = 0.0;
    } else {
        let hi2_up = mul_up(t.hi, t.hi);
        while ylo > 0.0 {
            let y3_up = mul_up(mul_up(ylo, ylo), ylo);
            if mul_up(y3_up, hi2_up) <= 1.0 {
                break;
            }
            ylo = ylo.next_down();
        }
    }
    let mut yhi = t.lo.powf(-2.0 / 3.0).next_up();
    if !yhi.is_finite() {
        yhi = f64::INFINITY;
    } else {
        let lo2_dn = mul_dn(t.lo, t.lo);
        if lo2_dn <= 0.0 {
            yhi = f64::INFINITY;
        } else {
            while yhi.is_finite() {
                let y3_dn = mul_dn(mul_dn(yhi, yhi), yhi);
                if mul_dn(y3_dn, lo2_dn) >= 1.0 {
                    break;
                }
                yhi = yhi.next_up();
            }
        }
    }
    Iv::new(ylo, yhi)
}

/// Certified lower bound on `t^(-2/3)` for a single positive `t_hi`.
pub fn phi_lower_at(t_hi: f64) -> f64 {
    phi_iv(Iv::point(t_hi)).lo
}

/// Certified upper bound on `t^(-2/3)` for a single positive `t_lo`.
pub fn phi_upper_at(t_lo: f64) -> f64 {
    phi_iv(Iv::point(t_lo)).hi
}

/// Enclosure of `dphi(t) = -(2/3) * phi(t) / t` given `t > 0` and `phi(t)`.
fn dphi_iv(t: Iv, p: Iv) -> Iv {
    let ratio = p.div_pos(t); // > 0
    // -(2/3) * ratio in [ -2/3 * ratio.hi, -2/3 * ratio.lo ]
    let two_thirds_up = div_up(2.0, 3.0);
    let two_thirds_dn = div_dn(2.0, 3.0);
    Iv::new(-mul_up(two_thirds_up, ratio.hi), -mul_dn(two_thirds_dn, ratio.lo))
}

#[allow(dead_code)]
#[derive(Clone, Debug)]
pub struct CertifiedRoot2D {
    pub u_box: Iv,
    pub v_box: Iv,
    pub u_mid: f64,
    pub v_mid: f64,
    pub det_sign: i32,
    pub det_box: Iv,
    pub is_dplus: bool,
    pub z1_sq_lo: f64,
    pub z2_sq_lo: f64,
    pub max_newton_err: f64,
}

#[derive(Clone, Debug)]
pub struct CompleteResult2D {
    pub complete: bool,
    pub roots: Vec<CertifiedRoot2D>,
    pub boxes_evaluated: usize,
    pub boxes_pruned_collar: usize,
    pub boxes_pruned_interval: usize,
    pub boxes_pruned_krawczyk: usize,
    pub degree_dplus: i32,
    pub degree_dminus: i32,
}

struct Params {
    m1: f64,
    m2: f64,
    m5: f64,
    /// Origin collar radius: for u <= rho and |v| <= rho, all t_* in [9/10, 11/10],
    /// so all squared distances in [11/12, 13/12] => |3F1-2F2|+|3F2-2F1| > 0.
    rho: f64,
    /// Uniform lower bound on c^2 and d^2 on all of D+ U D-.
    cd_min_sq: f64,
}

impl Params {
    fn new(m1: f64, m2: f64, m5: f64) -> Self {
        // Need max(u, |v|) <= rho to guarantee:
        //   rho^2 <= 1/10  AND  2*(m1 + m2)*rho^2 / m5 <= 1/10
        // Using conservative downward rounding:
        let denom = mul_up(20.0, add_up(m1, m2));
        let bound_sq = div_dn(m5, denom).min(0.09);
        let mut rho = bound_sq.sqrt().next_down().min(0.25);
        while rho > 0.0 {
            let r2_up = mul_up(rho, rho);
            let tc_dev = div_up(mul_up(mul_up(2.0, add_up(m1, m2)), r2_up), m5);
            if r2_up <= 0.1 && tc_dev <= 0.1 {
                break;
            }
            rho = (rho * 0.99).next_down();
        }
        // T_max = 1 + 2*(m1 + m2)/m5 (upper bound on t_c/m5 and t_d/m5 on [0,1]x[-1,1])
        let t_max = add_up(1.0, div_up(mul_up(2.0, add_up(m1, m2)), m5));
        let cd_min_sq = phi_lower_at(t_max);
        Self { m1, m2, m5, rho, cd_min_sq }
    }

    fn eval_t(&self, u: Iv, v: Iv) -> (Iv, Iv, Iv, Iv, Iv) {
        let one = Iv::point(1.0);
        let ta = one.sub(u.sq());
        let tb = one.sub(v.sq());
        let te = one.sub(u.mul(v));
        let x = u.scale(2.0 * self.m1).add(v.scale(2.0 * self.m2));
        let inv_m5 = Iv::new(div_dn(1.0, self.m5), div_up(1.0, self.m5));
        let tc = one.add(u.mul(x).mul(inv_m5));
        let td = one.add(v.mul(x).mul(inv_m5));
        (ta, tb, te, tc, td)
    }

    fn eval_f(&self, u: Iv, v: Iv) -> Option<(Iv, Iv)> {
        let (ta, tb, te, tc, td) = self.eval_t(u, v);
        if ta.lo <= 0.0 || tb.lo <= 0.0 || te.lo <= 0.0 || tc.lo <= 0.0 || td.lo <= 0.0 {
            return None;
        }
        let a2 = phi_iv(ta);
        let b2 = phi_iv(tb);
        let e2 = phi_iv(te);
        let c2 = phi_iv(tc);
        let d2 = phi_iv(td);
        let cde = c2.add(d2).sub(e2);
        let f1 = u.scale(self.m1).mul(c2.scale(4.0).sub(a2)).add(v.scale(2.0 * self.m2).mul(cde));
        let f2 = v.scale(self.m2).mul(d2.scale(4.0).sub(b2)).add(u.scale(2.0 * self.m1).mul(cde));
        Some((f1, f2))
    }

    fn eval_fj(&self, u: Iv, v: Iv) -> Option<((Iv, Iv), (Iv, Iv, Iv, Iv))> {
        let (ta, tb, te, tc, td) = self.eval_t(u, v);
        if ta.lo <= 0.0 || tb.lo <= 0.0 || te.lo <= 0.0 || tc.lo <= 0.0 || td.lo <= 0.0 {
            return None;
        }
        let a2 = phi_iv(ta);
        let b2 = phi_iv(tb);
        let e2 = phi_iv(te);
        let c2 = phi_iv(tc);
        let d2 = phi_iv(td);
        let cde = c2.add(d2).sub(e2);
        let f1 = u.scale(self.m1).mul(c2.scale(4.0).sub(a2)).add(v.scale(2.0 * self.m2).mul(cde));
        let f2 = v.scale(self.m2).mul(d2.scale(4.0).sub(b2)).add(u.scale(2.0 * self.m1).mul(cde));

        let dpa = dphi_iv(ta, a2);
        let dpb = dphi_iv(tb, b2);
        let dpe = dphi_iv(te, e2);
        let dpc = dphi_iv(tc, c2);
        let dpd = dphi_iv(td, d2);

        let inv_m5 = Iv::new(div_dn(1.0, self.m5), div_up(1.0, self.m5));
        let da_u = dpa.mul(u.scale(-2.0));
        let db_v = dpb.mul(v.scale(-2.0));
        let de_u = dpe.mul(v.neg());
        let de_v = dpe.mul(u.neg());
        let dc_u = dpc.mul(u.scale(4.0 * self.m1).add(v.scale(2.0 * self.m2)).mul(inv_m5));
        let dc_v = dpc.mul(u.scale(2.0 * self.m2).mul(inv_m5));
        let dd_u = dpd.mul(v.scale(2.0 * self.m1).mul(inv_m5));
        let dd_v = dpd.mul(u.scale(2.0 * self.m1).add(v.scale(4.0 * self.m2)).mul(inv_m5));

        let dcde_u = dc_u.add(dd_u).sub(de_u);
        let dcde_v = dc_v.add(dd_v).sub(de_v);

        let j11 = c2.scale(4.0).sub(a2).scale(self.m1)
            .add(u.scale(self.m1).mul(dc_u.scale(4.0).sub(da_u)))
            .add(v.scale(2.0 * self.m2).mul(dcde_u));
        let j12 = u.scale(self.m1).mul(dc_v.scale(4.0))
            .add(cde.scale(2.0 * self.m2))
            .add(v.scale(2.0 * self.m2).mul(dcde_v));
        let j21 = v.scale(self.m2).mul(dd_u.scale(4.0))
            .add(cde.scale(2.0 * self.m1))
            .add(u.scale(2.0 * self.m1).mul(dcde_u));
        let j22 = d2.scale(4.0).sub(b2).scale(self.m2)
            .add(v.scale(self.m2).mul(dd_v.scale(4.0).sub(db_v)))
            .add(u.scale(2.0 * self.m1).mul(dcde_v));

        Some(((f1, f2), (j11, j12, j21, j22)))
    }

    /// Sound analytic collar pruning for a box `u x v` intersecting `D+` (`is_dplus == true`)
    /// or `D-` (`is_dplus == false`). Returns `true` ONLY when proved zero-free on `(u x v) \cap D^\pm`.
    fn prune_by_collar(&self, u: Iv, v: Iv, is_dplus: bool) -> bool {
        let (ta, tb, te, tc, td) = self.eval_t(u, v);

        // 0. Empty intersection with D^\pm
        if ta.hi <= 0.0 || tb.hi <= 0.0 || te.hi <= 0.0 || tc.hi <= 0.0 || td.hi <= 0.0 {
            return true;
        }

        // 1. Origin collar: u <= rho and |v| <= rho => no zeros in (0, rho] x [-rho, rho]
        if u.hi <= self.rho && v.mag() <= self.rho {
            return true;
        }

        // 2. Near u = 0 axis with |v| >= rho (proved in Lean: F1 has sign of v):
        let v_min_abs = if is_dplus { v.lo } else { -v.hi };
        if v_min_abs >= self.rho && u.hi > 0.0 && ta.lo > 0.0 && te.lo > 0.0 && tc.lo > 0.0 {
            let a2_hi = phi_iv(ta).hi;
            let c2_iv = phi_iv(tc);
            let e2_iv = phi_iv(te);
            // c^2 + d^2 - e^2 >= c2.lo + cd_min_sq - e2.hi
            let cde_lo = sub_dn(add_dn(c2_iv.lo, self.cd_min_sq), e2_iv.hi);
            if cde_lo > 0.0 {
                // |m1*u*(4c^2 - a^2)| <= m1 * u.hi * max(4*c2.hi, a2_hi)
                let term1_mag = mul_up(mul_up(self.m1, u.hi), mul_up(4.0, c2_iv.hi).max(a2_hi));
                let term2_mag = mul_dn(mul_dn(2.0 * self.m2, v_min_abs), cde_lo);
                if term1_mag < term2_mag {
                    return true;
                }
            }
        }

        // 3. Near v = 0 axis with u >= rho (proved in Lean: F2 > 0):
        let v_max_abs = v.mag();
        if u.lo >= self.rho && v_max_abs > 0.0 && tb.lo > 0.0 && te.lo > 0.0 && td.lo > 0.0 {
            let b2_hi = phi_iv(tb).hi;
            let d2_iv = phi_iv(td);
            let e2_iv = phi_iv(te);
            let cde_lo = sub_dn(add_dn(self.cd_min_sq, d2_iv.lo), e2_iv.hi);
            if cde_lo > 0.0 {
                let term1_mag = mul_up(mul_up(self.m2, v_max_abs), mul_up(4.0, d2_iv.hi).max(b2_hi));
                let term2_mag = mul_dn(mul_dn(2.0 * self.m1, u.lo), cde_lo);
                if term1_mag < term2_mag {
                    return true;
                }
            }
        }

        if is_dplus {
            // 4a. D+ outer u -> 1^- collar: c^2 < 1, d^2 < 1, e^2 > 1 => F1 < m1*u*(4 - a^2) + 2*m2*v.
            // If u.lo > 0 and ta.hi > 0: a^2 >= phi_lower_at(ta.hi) on ALL of B \cap D+ (even if ta.lo <= 0!).
            if u.lo > 0.0 && ta.hi > 0.0 {
                let a2_lo = phi_lower_at(ta.hi);
                if a2_lo > 4.0 {
                    let neg_part = mul_dn(mul_dn(self.m1, u.lo), sub_dn(a2_lo, 4.0));
                    let pos_part = mul_up(2.0 * self.m2, v.hi);
                    if neg_part > pos_part {
                        return true;
                    }
                }
            }
            // 4b. D+ outer v -> 1^- collar:
            if v.lo > 0.0 && tb.hi > 0.0 {
                let b2_lo = phi_lower_at(tb.hi);
                if b2_lo > 4.0 {
                    let neg_part = mul_dn(mul_dn(self.m2, v.lo), sub_dn(b2_lo, 4.0));
                    let pos_part = mul_up(2.0 * self.m1, u.hi);
                    if neg_part > pos_part {
                        return true;
                    }
                }
            }
        } else {
            // D- (u > 0, v < 0):
            // 5a. tc -> 0^+ collar: if tc.hi < 1 (i.e. tc < m5 on all of B), then td > m5 => d^2 < 1, e^2 < 1.
            // In F2 = 4*m2*v*d^2 + (-m2*v)*b^2 + 2*m1*u*c^2 + 2*m1*u*(d^2 - e^2):
            // Since (-m2*v)*b^2 > 0, d^2 > 0, d^2 < 1, e^2 < 1, v < 0:
            //   F2 > 2*m1*u.lo * c2_lo - 4*m2*(-v.lo) - 2*m1*u.hi
            if u.lo > 0.0 && tc.hi < 1.0 && tc.hi > 0.0 {
                let c2_lo = phi_lower_at(tc.hi);
                let pos_part = mul_dn(mul_dn(2.0 * self.m1, u.lo), c2_lo);
                let neg_part = add_up(mul_up(4.0 * self.m2, -v.lo), mul_up(2.0 * self.m1, u.hi));
                if pos_part > neg_part {
                    return true;
                }
            }
            // 5b. td -> 0^+ collar: if td.hi < 1, then tc > m5 => c^2 < 1, e^2 < 1.
            // In F1 = 4*m1*u*c^2 - m1*u*a^2 + 2*m2*v*d^2 + 2*m2*v*(c^2 - e^2):
            // Since -m1*u*a^2 < 0, c^2 < 1, e^2 < 1, v < 0:
            //   F1 < -2*m2*(-v.hi)*d2_lo + 4*m1*u.hi + 2*m2*(-v.lo)
            if v.hi < 0.0 && td.hi < 1.0 && td.hi > 0.0 {
                let d2_lo = phi_lower_at(td.hi);
                let neg_part = mul_dn(mul_dn(2.0 * self.m2, -v.hi), d2_lo);
                let pos_part = add_up(mul_up(4.0 * self.m1, u.hi), mul_up(2.0 * self.m2, -v.lo));
                if neg_part > pos_part {
                    return true;
                }
            }
            // 5c. u -> 1^- collar with tc bounded below (tc.lo > 0):
            // F1 = m1*u*(4*c^2 - a^2) + 2*m2*v*(c^2 + d^2) - 2*m2*v*e^2 < m1*u*(4*c2_hi - a2_lo) + 2*m2*(-v.lo)
            if u.lo > 0.0 && tc.lo > 0.0 && ta.hi > 0.0 {
                let c2_hi = phi_upper_at(tc.lo);
                let a2_lo = phi_lower_at(ta.hi);
                let diff = sub_dn(a2_lo, mul_up(4.0, c2_hi));
                if diff > 0.0 {
                    let neg_part = mul_dn(mul_dn(self.m1, u.lo), diff);
                    let pos_part = mul_up(2.0 * self.m2, -v.lo);
                    if neg_part > pos_part {
                        return true;
                    }
                }
            }
            // 5d. v -> -1^+ collar with td bounded below (td.lo > 0):
            // F2 = m2*v*(4*d^2 - b^2) + 2*m1*u*(c^2 + d^2) - 2*m1*u*e^2 > m2*(-v.hi)*(b2_lo - 4*d2_hi) - 2*m1*u.hi
            if v.hi < 0.0 && td.lo > 0.0 && tb.hi > 0.0 {
                let d2_hi = phi_upper_at(td.lo);
                let b2_lo = phi_lower_at(tb.hi);
                let diff = sub_dn(b2_lo, mul_up(4.0, d2_hi));
                if diff > 0.0 {
                    let pos_part = mul_dn(mul_dn(self.m2, -v.hi), diff);
                    let neg_part = mul_up(2.0 * self.m1, u.hi);
                    if pos_part > neg_part {
                        return true;
                    }
                }
            }
        }
        false
    }

    /// 2D Krawczyk test on box `u x v`.
    /// Returns:
    ///   - `Ok(None)` if proved NO zero in `u x v` (`K(B) \cap B = \emptyset`),
    ///   - `Ok(Some(det_box))` if proved UNIQUE simple zero in `u x v` (`K(B) \subset int(B)` and `||I - Y J||_inf < 1`),
    ///   - `Err(())` if inconclusive.
    fn krawczyk_test(&self, u: Iv, v: Iv) -> Result<Option<Iv>, ()> {
        let ((_, _), (j11, j12, j21, j22)) = self.eval_fj(u, v).ok_or(())?;
        let u0 = u.mid();
        let v0 = v.mid();
        let (f1_0, f2_0) = self.eval_f(Iv::point(u0), Iv::point(v0)).ok_or(())?;

        let jm11 = j11.mid();
        let jm12 = j12.mid();
        let jm21 = j21.mid();
        let jm22 = j22.mid();
        let det_m = jm11 * jm22 - jm12 * jm21;
        if det_m.abs() < 1e-18 || !det_m.is_finite() {
            return Err(());
        }
        let y11 = jm22 / det_m;
        let y12 = -jm12 / det_m;
        let y21 = -jm21 / det_m;
        let y22 = jm11 / det_m;

        // M = I - Y * J(B)
        let one = Iv::point(1.0);
        let m11 = one.sub(j11.scale(y11).add(j21.scale(y12)));
        let m12 = j12.scale(y11).add(j22.scale(y12)).neg();
        let m21 = j11.scale(y21).add(j21.scale(y22)).neg();
        let m22 = one.sub(j12.scale(y21).add(j22.scale(y22)));

        let du = u.sub(Iv::point(u0));
        let dv = v.sub(Iv::point(v0));

        // K = p0 - Y * F(p0) + M * (B - p0)
        let yf1 = f1_0.scale(y11).add(f2_0.scale(y12));
        let yf2 = f1_0.scale(y21).add(f2_0.scale(y22));
        let ku = Iv::point(u0).sub(yf1).add(m11.mul(du).add(m12.mul(dv)));
        let kv = Iv::point(v0).sub(yf2).add(m21.mul(du).add(m22.mul(dv)));

        // Disjoint => no root!
        if ku.hi < u.lo || ku.lo > u.hi || kv.hi < v.lo || kv.lo > v.hi {
            return Ok(None);
        }

        // Strict inclusion + contraction => unique simple root!
        let norm1 = add_up(m11.mag(), m12.mag());
        let norm2 = add_up(m21.mag(), m22.mag());
        let contr = norm1.max(norm2);
        if ku.lo > u.lo && ku.hi < u.hi && kv.lo > v.lo && kv.hi < v.hi && contr < 1.0 {
            let det_box = j11.mul(j22).sub(j12.mul(j21));
            if det_box.lo > 0.0 || det_box.hi < 0.0 {
                return Ok(Some(det_box));
            }
        }
        Err(())
    }

    /// Polish `(u0, v0)` with floating-point Newton steps and attempt to certify a tight
    /// isolating box around the root (plus a larger uniqueness shield box to prune neighbors).
    fn try_certify_near(&self, u0: f64, v0: f64, is_dplus: bool) -> Option<(CertifiedRoot2D, Iv, Iv)> {
        let mut u = u0;
        let mut v = v0;
        for _ in 0..12 {
            let ((f1, f2), (j11, j12, j21, j22)) = self.eval_fj(Iv::point(u), Iv::point(v))?;
            let det = j11.mid() * j22.mid() - j12.mid() * j21.mid();
            if det.abs() < 1e-18 || !det.is_finite() {
                return None;
            }
            let du = (j22.mid() * f1.mid() - j12.mid() * f2.mid()) / det;
            let dv = (-j21.mid() * f1.mid() + j11.mid() * f2.mid()) / det;
            u -= du;
            v -= dv;
            if !(u > 0.0 && u < 1.0 && (if is_dplus { v > 0.0 && v < 1.0 } else { v > -1.0 && v < 0.0 })) {
                return None;
            }
            if du.abs().max(dv.abs()) < 1e-15 {
                break;
            }
        }
        // 1. Certify a tight enclosure box around (u, v)
        let mut tight: Option<(Iv, Iv, Iv)> = None;
        for &rad in &[1e-13, 1e-12, 1e-11, 1e-10, 1e-9, 1e-8, 1e-7, 1e-6] {
            let bu = Iv::new(u - rad, u + rad);
            let bv = Iv::new(v - rad, v + rad);
            if bu.lo <= 0.0 || bu.hi >= 1.0 { continue; }
            if is_dplus && (bv.lo <= 0.0 || bv.hi >= 1.0) { continue; }
            if !is_dplus && (bv.lo <= -1.0 || bv.hi >= 0.0) { continue; }
            if let Ok(Some(det_box)) = self.krawczyk_test(bu, bv) {
                tight = Some((bu, bv, det_box));
                break;
            }
        }
        let (u_box, v_box, det_box) = tight?;
        // 2. Also find the largest certified uniqueness shield box containing the tight box
        //    so any adjacent bisection boxes touching the root are immediately absorbed!
        let mut shield_u = u_box;
        let mut shield_v = v_box;
        for &rad in &[1e-2, 5e-3, 2e-3, 1e-3, 5e-4, 2e-4, 1e-4, 5e-5, 1e-5, 1e-6] {
            let bu = Iv::new(u - rad, u + rad);
            let bv = Iv::new(v - rad, v + rad);
            if bu.lo <= 0.0 || bu.hi >= 1.0 { continue; }
            if is_dplus && (bv.lo <= 0.0 || bv.hi >= 1.0) { continue; }
            if !is_dplus && (bv.lo <= -1.0 || bv.hi >= 0.0) { continue; }
            if let Ok(Some(_)) = self.krawczyk_test(bu, bv) {
                shield_u = bu;
                shield_v = bv;
                break;
            }
        }

        // Verify strict 3D realizability (4c^2 > a^2 and 4d^2 > b^2) on u_box x v_box
        let (ta, tb, _te, tc, td) = self.eval_t(u_box, v_box);
        let a2 = phi_iv(ta);
        let b2 = phi_iv(tb);
        let c2 = phi_iv(tc);
        let d2 = phi_iv(td);
        let z1_sq_lo = c2.sub(a2.scale(0.25)).lo;
        let z2_sq_lo = d2.sub(b2.scale(0.25)).lo;
        assert!(z1_sq_lo > 0.0 && z2_sq_lo > 0.0, "Strict 3D realizability failed!");

        // Independent check of all 15 Cartesian Newtonian equations at the midpoint
        let um = u_box.mid();
        let vm = v_box.mid();
        let am = (1.0 - um * um).powf(-1.0 / 3.0);
        let bm = (1.0 - vm * vm).powf(-1.0 / 3.0);
        let xm = 0.5 * am;
        let ym = 0.5 * bm;
        let cap_m = 2.0 * self.m1 + 2.0 * self.m2 + self.m5;
        let xx = 2.0 * self.m1 * um + 2.0 * self.m2 * vm;
        let cm = (1.0 + um * xx / self.m5).powf(-1.0 / 3.0);
        let z1 = (cm * cm - xm * xm).max(0.0).sqrt();
        let z2 = -(self.m1 * um / (self.m2 * vm)) * z1;
        let qs = [
            [xm, 0.0, z1],
            [-xm, 0.0, z1],
            [0.0, ym, z2],
            [0.0, -ym, z2],
            [0.0, 0.0, 0.0],
        ];
        let ms = [self.m1, self.m1, self.m2, self.m2, self.m5];
        let mut qcm = [0.0; 3];
        for i in 0..5 {
            for k in 0..3 {
                qcm[k] += ms[i] * qs[i][k] / cap_m;
            }
        }
        let mut max_err = 0.0f64;
        for i in 0..5 {
            for k in 0..3 {
                let mut acc = 0.0;
                for j in 0..5 {
                    if i == j { continue; }
                    let dx = qs[j][0] - qs[i][0];
                    let dy = qs[j][1] - qs[i][1];
                    let dz = qs[j][2] - qs[i][2];
                    let r2 = dx * dx + dy * dy + dz * dz;
                    let r3 = r2 * r2.sqrt();
                    acc += ms[j] * (qs[j][k] - qs[i][k]) / r3;
                }
                let err = (acc + cap_m * (qs[i][k] - qcm[k])).abs();
                if err > max_err { max_err = err; }
            }
        }

        let det_sign = if det_box.lo > 0.0 { 1 } else { -1 };
        let root = CertifiedRoot2D {
            u_box,
            v_box,
            u_mid: um,
            v_mid: vm,
            det_sign,
            det_box,
            is_dplus,
            z1_sq_lo,
            z2_sq_lo,
            max_newton_err: max_err,
        };
        Some((root, shield_u, shield_v))
    }
}

fn box_contained(inner_u: Iv, inner_v: Iv, outer_u: Iv, outer_v: Iv) -> bool {
    inner_u.lo >= outer_u.lo && inner_u.hi <= outer_u.hi
        && inner_v.lo >= outer_v.lo && inner_v.hi <= outer_v.hi
}

fn boxes_disjoint(a_u: Iv, a_v: Iv, b_u: Iv, b_v: Iv) -> bool {
    a_u.hi < b_u.lo || b_u.hi < a_u.lo || a_v.hi < b_v.lo || b_v.hi < a_v.lo
}

/// Exhaustively enumerate and certify ALL real solutions of `(F1, F2) = (0, 0)` on `D+ U D-`.
pub fn certify_complete_2d(m1: f64, m2: f64, m5: f64) -> CompleteResult2D {
    let p = Params::new(m1, m2, m5);
    let mut roots: Vec<CertifiedRoot2D> = Vec::new();
    let mut shields: Vec<(Iv, Iv)> = Vec::new();
    let mut boxes_evaluated = 0usize;
    let mut boxes_pruned_collar = 0usize;
    let mut boxes_pruned_interval = 0usize;
    let mut boxes_pruned_krawczyk = 0usize;
    let mut failed_boxes = 0usize;

    for &is_dplus in &[true, false] {
        let mut stack: Vec<(Iv, Iv)> = vec![if is_dplus {
            (Iv::new(0.0, 1.0), Iv::new(0.0, 1.0))
        } else {
            (Iv::new(0.0, 1.0), Iv::new(-1.0, 0.0))
        }];

        while let Some((u, v)) = stack.pop() {
            boxes_evaluated += 1;

            // 1. Already contained inside a certified uniqueness shield box?
            if shields.iter().any(|&(su, sv)| box_contained(u, v, su, sv)) {
                boxes_pruned_krawczyk += 1;
                continue;
            }

            // 2. Analytic boundary collar pruning (exact Lean-proved theorems)
            if p.prune_by_collar(u, v, is_dplus) {
                boxes_pruned_collar += 1;
                continue;
            }

            // 3. Direct outward-rounded interval evaluation of (F1, F2)
            if let Some((f1, f2)) = p.eval_f(u, v) {
                if !f1.contains_zero() || !f2.contains_zero() {
                    boxes_pruned_interval += 1;
                    continue;
                }
            }

            let w = u.width().max(v.width());

            // 4. Krawczyk test on sufficiently small interior boxes
            if w <= 2e-2 {
                match p.krawczyk_test(u, v) {
                    Ok(None) => {
                        boxes_pruned_krawczyk += 1;
                        continue;
                    }
                    Ok(Some(_)) => {
                        // A unique root exists inside u x v! Polish & certify tight box + shield.
                        if let Some((root, su, sv)) = p.try_certify_near(u.mid(), v.mid(), is_dplus) {
                            let dup = roots.iter().any(|r| {
                                !boxes_disjoint(r.u_box, r.v_box, root.u_box, root.v_box)
                            });
                            if !dup {
                                // Ensure new shield does not overlap any existing tight root box
                                let mut final_su = su;
                                let mut final_sv = sv;
                                if roots.iter().any(|r| !boxes_disjoint(r.u_box, r.v_box, final_su, final_sv)) {
                                    final_su = root.u_box;
                                    final_sv = root.v_box;
                                }
                                shields.push((final_su, final_sv));
                                roots.push(root);
                            }
                            if shields.iter().any(|&(su2, sv2)| box_contained(u, v, su2, sv2)) {
                                boxes_pruned_krawczyk += 1;
                                continue;
                            }
                        }
                    }
                    Err(()) => {
                        // Also try polishing from midpoint if small enough, to build a shield early
                        if w <= 1e-3 {
                            if let Some((root, su, sv)) = p.try_certify_near(u.mid(), v.mid(), is_dplus) {
                                let dup = roots.iter().any(|r| {
                                    !boxes_disjoint(r.u_box, r.v_box, root.u_box, root.v_box)
                                });
                                if !dup {
                                    let mut final_su = su;
                                    let mut final_sv = sv;
                                    if roots.iter().any(|r| !boxes_disjoint(r.u_box, r.v_box, final_su, final_sv)) {
                                        final_su = root.u_box;
                                        final_sv = root.v_box;
                                    }
                                    shields.push((final_su, final_sv));
                                    roots.push(root);
                                }
                                if shields.iter().any(|&(su2, sv2)| box_contained(u, v, su2, sv2)) {
                                    boxes_pruned_krawczyk += 1;
                                    continue;
                                }
                            }
                        }
                    }
                }
            }

            if w < 1e-13 {
                failed_boxes += 1;
                continue;
            }

            // 5. Bisect the wider dimension
            if u.width() >= v.width() {
                let um = u.mid();
                stack.push((Iv::new(u.lo, um), v));
                stack.push((Iv::new(um, u.hi), v));
            } else {
                let vm = v.mid();
                stack.push((u, Iv::new(v.lo, vm)));
                stack.push((u, Iv::new(vm, v.hi)));
            }
        }
    }

    // Verify all certified root boxes are strictly pairwise disjoint!
    let mut all_disjoint = true;
    for i in 0..roots.len() {
        for j in (i + 1)..roots.len() {
            if !boxes_disjoint(roots[i].u_box, roots[i].v_box, roots[j].u_box, roots[j].v_box) {
                all_disjoint = false;
            }
        }
    }

    roots.sort_by(|a, b| a.u_mid.total_cmp(&b.u_mid));
    let degree_dplus: i32 = roots.iter().filter(|r| r.is_dplus).map(|r| r.det_sign).sum();
    let degree_dminus: i32 = roots.iter().filter(|r| !r.is_dplus).map(|r| r.det_sign).sum();

    CompleteResult2D {
        complete: failed_boxes == 0 && all_disjoint,
        roots,
        boxes_evaluated,
        boxes_pruned_collar,
        boxes_pruned_interval,
        boxes_pruned_krawczyk,
        degree_dplus,
        degree_dminus,
    }
}
