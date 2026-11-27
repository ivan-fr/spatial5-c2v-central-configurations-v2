mod complete2d;

use complete2d::certify_complete_2d;
use pandsysroots::{C, Options, Poly, System};
use std::collections::BTreeMap;
use std::time::Instant;

/// Exact 7-variable Cartesian polynomial system for strictly 3D C_{2v} bi-symmetric
/// 5-body central configurations with positive masses (m1, m1, m2, m2, m5).
/// Note: Because the 7-variable Cartesian polynomial system carries degenerate planar
/// (z1 = z2 = 0) and zero-distance loci, `pandsysroots` certifies existence of isolated
/// complex/real roots while `complete2d` certifies global REAL COMPLETENESS on ALL of D+ U D-.
fn poly7(terms: &[([u32; 7], f64)]) -> Poly {
    let mut map: BTreeMap<[u32; 7], f64> = BTreeMap::new();
    for &(e, v) in terms {
        if v.abs() > 0.0 {
            *map.entry(e).or_insert(0.0) += v;
        }
    }
    let vec: Vec<(Vec<u32>, C)> = map
        .into_iter()
        .filter(|(_, v)| v.abs() > 1e-15)
        .map(|(e, v)| (e.to_vec(), C::new(v, 0.0)))
        .collect();
    Poly::new(7, &vec)
}

#[allow(dead_code)]
#[derive(Clone, Debug)]
struct Sol3D {
    x: f64,
    y: f64,
    z1: f64,
    z2: f64,
    u: f64,
    v: f64,
    rad: f64,
    max_newton_err: f64,
}

fn solve_pandsysroots_cross_check(m1: f64, m2: f64, m5: f64) -> (Vec<Sol3D>, usize, usize, usize, bool, f64) {
    let t0 = Instant::now();
    let cap_m = 2.0 * m1 + 2.0 * m2 + m5;

    let p0 = poly7(&[([2,0,0,0,0,0,0], 1.0), ([0,0,2,0,0,0,0], 1.0), ([0,0,0,0,2,0,0], -1.0)]);
    let p1 = poly7(&[([0,2,0,0,0,0,0], 1.0), ([0,0,0,2,0,0,0], 1.0), ([0,0,0,0,0,2,0], -1.0)]);
    let p2 = poly7(&[([0,0,0,0,2,0,0], 1.0), ([0,0,0,0,0,2,0], 1.0), ([0,0,1,1,0,0,0], -2.0), ([0;7], -1.0)]);
    let p3 = poly7(&[
        ([3,0,0,0,3,0,1], 4.0),
        ([3,0,0,0,3,0,0], -8.0 * m2),
        ([0,0,0,0,3,0,0], -m1),
        ([3,0,0,0,0,0,0], -4.0 * m5),
    ]);
    let p4 = poly7(&[
        ([0,3,0,0,0,3,1], 4.0),
        ([0,3,0,0,0,3,0], -8.0 * m1),
        ([0,0,0,0,0,3,0], -m2),
        ([0,3,0,0,0,0,0], -4.0 * m5),
    ]);
    let p5 = poly7(&[
        ([0,0,1,0,0,3,0], m1 * cap_m),
        ([0,0,1,0,3,3,1], -m1),
        ([0,0,0,1,3,0,0], m2 * cap_m),
        ([0,0,0,1,3,3,1], -m2),
    ]);
    let p6 = poly7(&[
        ([0,0,1,0,3,0,0], -2.0 * m2 * cap_m),
        ([0,0,1,0,3,0,1], 2.0 * m2 + m5),
        ([0,0,1,0,0,0,0], -m5 * cap_m),
        ([0,0,0,1,3,0,0], 2.0 * m2 * cap_m),
        ([0,0,0,1,3,0,1], -2.0 * m2),
    ]);

    let sys = System::new(vec![p0, p1, p2, p3, p4, p5, p6]);
    let mut opts = Options::default();
    opts.retries = 4;
    opts.restarts = 2;
    let sol = pandsysroots::solve(&sys, &opts);
    let cert = sol.balls.iter().filter(|b| b.certified).count();

    let mut sols: Vec<Sol3D> = Vec::new();
    for b in &sol.balls {
        if !b.certified { continue; }
        if !b.center.iter().all(|z| z.im.abs() < b.radius.max(1e-9)) { continue; }
        let (x, y, mut z1, mut z2, c, d, lam) = (
            b.center[0].re, b.center[1].re, b.center[2].re, b.center[3].re,
            b.center[4].re, b.center[5].re, b.center[6].re,
        );
        if x <= 1e-5 || y <= 1e-5 || c <= 1e-5 || d <= 1e-5 || lam <= 1e-5 { continue; }
        if z1.abs() <= 1e-5 || z2.abs() <= 1e-5 { continue; }
        if z1 < 0.0 { z1 = -z1; z2 = -z2; }

        let zcm = (2.0 * m1 * z1 + 2.0 * m2 * z2) / cap_m;
        let e1x = (-m1 / (4.0 * x * x) - 2.0 * m2 * x - m5 * x / (c * c * c) + lam * x).abs();
        let e1z = (2.0 * m2 * (z2 - z1) - m5 * z1 / (c * c * c) + lam * (z1 - zcm)).abs();
        let e3y = (-m2 / (4.0 * y * y) - 2.0 * m1 * y - m5 * y / (d * d * d) + lam * y).abs();
        let e3z = (2.0 * m1 * (z1 - z2) - m5 * z2 / (d * d * d) + lam * (z2 - zcm)).abs();
        let e5z = (2.0 * m1 * z1 / (c * c * c) + 2.0 * m2 * z2 / (d * d * d) - lam * zcm).abs();
        let e_g0 = (x * x + z1 * z1 - c * c).abs();
        let e_g1 = (y * y + z2 * z2 - d * d).abs();
        let e_g2 = (c * c + d * d - 2.0 * z1 * z2 - 1.0).abs();
        let max_err = e1x.max(e1z).max(e3y).max(e3z).max(e5z).max(e_g0).max(e_g1).max(e_g2);
        if max_err > 1e-7 { continue; }

        let u = (1.0 - (cap_m / lam) / (8.0 * x * x * x)).max(0.0).sqrt();
        let v_abs = (1.0 - (cap_m / lam) / (8.0 * y * y * y)).max(0.0).sqrt();
        let v = if z1 * z2 < 0.0 { v_abs } else { -v_abs };

        if let Some(existing) = sols.iter_mut().find(|s| {
            (s.x - x).abs() + (s.y - y).abs() + (s.z1 - z1).abs() + (s.z2 - z2).abs() < 1e-4
        }) {
            if b.radius < existing.rad { existing.rad = b.radius; }
            continue;
        }
        sols.push(Sol3D { x, y, z1, z2, u, v, rad: b.radius, max_newton_err: max_err });
    }
    sols.sort_by(|a, b| a.u.total_cmp(&b.u));
    (sols, sol.bound, cert, sol.balls.len(), sol.complete, t0.elapsed().as_secs_f64())
}

fn main() {
    let run_pandsys = !std::env::args().any(|a| a == "--2d-only");

    let cases: &[(&str, f64, f64, f64, usize, usize, usize)] = &[
        ("6-root symmetric (4 O(3))", 5.0,   5.0,   1.0,   6, 3, 3),
        ("6-root ASYMMETRIC (6 O(3))",20.0,  19.0,   1.0,   6, 3, 3),
        ("Equal masses",              1.0,   1.0,   1.0,   4, 1, 3),
        ("Below m_p* (1.67)",       100.0, 100.0, 167.0,   4, 1, 3),
        ("Above m_p* (1.68)",       100.0, 100.0, 168.0,   2, 1, 1),
        ("HJ m5=2*m1",                1.0,   1.0,   2.0,   2, 1, 1),
        ("HJ m1^2=2*m2*m5",           1.0,   2.0,   2.0,   2, 1, 1),
        ("HJ m1=2*m2",                2.0,   1.0,   1.0,   4, 1, 3),
        ("HJ 2*m2=2*m1+m5",           2.0,   3.0,   2.0,   4, 1, 3),
        ("Edge m1=4*m5",              4.0,   1.0,   1.0,   4, 1, 3),
    ];

    println!("==========================================================================================");
    println!("PHASE 1: CERTIFIED COMPLETE 2D OUTWARD-ROUNDED INTERVAL + KRAWCZYK ENUMERATION ON D+ U D-");
    println!("==========================================================================================");

    let mut all_2d_complete = true;
    let mut all_counts_match = true;
    let mut all_degrees_match = true;
    let mut all_pandsys_match = true;

    for &(label, m1, m2, m5, exp_tot, exp_dp, exp_dm) in cases {
        let t0 = Instant::now();
        let res = certify_complete_2d(m1, m2, m5);
        let dt = t0.elapsed().as_secs_f64();
        let n_dp = res.roots.iter().filter(|r| r.is_dplus).count();
        let n_dm = res.roots.iter().filter(|r| !r.is_dplus).count();
        let max_rad = res.roots.iter().map(|r| r.u_box.rad().max(r.v_box.rad())).fold(0.0f64, f64::max);
        let max_err = res.roots.iter().map(|r| r.max_newton_err).fold(0.0f64, f64::max);

        let ok = res.complete
            && res.roots.len() == exp_tot
            && n_dp == exp_dp
            && n_dm == exp_dm
            && res.degree_dplus == 1
            && res.degree_dminus == -1;
        if !res.complete { all_2d_complete = false; }
        if res.roots.len() != exp_tot || n_dp != exp_dp || n_dm != exp_dm { all_counts_match = false; }
        if res.degree_dplus != 1 || res.degree_dminus != -1 { all_degrees_match = false; }

        let tag = if ok { "COMPLETE" } else { "FAIL" };
        println!(
            "[{tag:8}] {label:28} ({m1},{m1},{m2},{m2},{m5}) | {dt:.3}s | boxes={:6} (col={}, iv={}, kr={}) | 3D={:2} (D+={}, D-={}) | deg=({:+},{:+}) | rad<={:.2e} err<={:.2e}",
            res.boxes_evaluated,
            res.boxes_pruned_collar,
            res.boxes_pruned_interval,
            res.boxes_pruned_krawczyk,
            res.roots.len(), n_dp, n_dm,
            res.degree_dplus, res.degree_dminus,
            max_rad, max_err
        );
        for (i, r) in res.roots.iter().enumerate() {
            let reg = if r.is_dplus { "D+ (4,1)" } else { "D- (3,2)" };
            println!(
                "    [{i}] {reg} u={:.12} v={:+.12} | sgn(det)={:+} | z1^2>={:.2e} z2^2>={:.2e} | rad={:.2e} err={:.2e}",
                r.u_mid, r.v_mid, r.det_sign, r.z1_sq_lo, r.z2_sq_lo,
                r.u_box.rad().max(r.v_box.rad()), r.max_newton_err
            );
        }

        if run_pandsys {
            let (psols, bound, cert, total_balls, ps_complete, ps_dt) = solve_pandsysroots_cross_check(m1, m2, m5);
            let matched = psols.len() == res.roots.len()
                && psols.iter().zip(res.roots.iter()).all(|(a, b)| {
                    (a.u - b.u_mid).abs() < 1e-6 && (a.v - b.v_mid).abs() < 1e-6
                });
            if !matched { all_pandsys_match = false; }
            println!(
                "    [pandsysroots 0.34.0 cross-check] {ps_dt:.2}s | bound={bound} | cert={cert}/{total_balls} | ps_complete={ps_complete} | 3D={} | matches_complete2d={matched}",
                psols.len()
            );
        }
    }

    println!("\n=== SUMMARY ===");
    println!("ALL 10 BENCHMARKS 2D-COMPLETE:   {all_2d_complete}");
    println!("ALL 10 BENCHMARKS EXACT COUNTS:  {all_counts_match}");
    println!("ALL 10 BENCHMARKS BROUWER DEGS:  {all_degrees_match}");
    if run_pandsys {
        println!("ALL 10 PANDSYSROOTS CROSS-CHECK: {all_pandsys_match}");
    }
    assert!(all_2d_complete && all_counts_match && all_degrees_match && all_pandsys_match);
}
