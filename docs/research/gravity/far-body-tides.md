---
description: The design of the laws for a far body's tide on a close pair, its averaged form, and the energy gravity stores.
---

# The tide of a far body on a close pair: a design note

This note says which laws the library gains for three bodies in which two are close and the third is far,
what each claims, where it holds, and what it is checked against. It was written before the programs and
brought up to date with them.

## The setting

Two bodies of masses m1 and m2 make a close pair, and a third of mass m3 is far from both. Positions are
written in Jacobi's vectors: q = x2 - x1 runs across the pair, and Y = x3 - c runs from the pair's centre
of mass c to the far body. With the share α = m1 / (m1 + m2) and β = 1 - α, the far body is Y + β q from
the first member and Y - α q from the second. Newton's potential energy of the far body with the pair is

    U = -G m3 (m1 + m2) [α / |Y + β q| + β / |Y - α q|].

Less the energy it would have with the pair's mass at its centre, -G m3 (m1 + m2) / |Y|, this is the tide.
Each inverse distance is a series in |q| / |Y| with Legendre's polynomials (Murray and Dermott 1999, §6.3;
Naoz 2016, eq. 2), so

    α / |Y + β q| + β / |Y - α q| - 1 / |Y| = Σ_{n ≥ 2} ν c_n |q|^n P_n(cos θ) / |Y|^(n + 1),

with ν = α β, c_n = α^(n-1) - (α - 1)^(n-1), and θ the angle between q and Y. The term n = 1 is zero
because q is measured from the centre of mass. So c_2 = 1, c_3 = α - β and c_4 = 1 - 3 ν. The series
converges while max(α, β) |q| < |Y|.

## What is added

`motion/far_body_tides` (new). All its formulas are exact: polynomials, divisions, and no roots unless the
caller passes one in. Numbers outside a formula's range are refused; unknowns are taken as they are. A number
with an error bound, such as a root the library made, is refused only when all of it is outside the range.

| Function | What it gives |
| --- | --- |
| `multipole_weights(order)` | the weights w_k with \|q\|^n \|Y\|^n P_n(cos θ) = Σ_k w_k (q·Y)^(n-2k) (q·q Y·Y)^k |
| `multipole(order, along, inner, outer)` | that sum, for along = q·Y, inner = q·q, outer = Y·Y |
| `pair_strength(order, share)` | c_n, for n ≥ 1 |
| `tide_term(order, share, along, inner, distance)` | ν c_n \|q\|^n P_n / R^(n+1), with along = q·Ŷ and R = \|Y\| |
| `tide(share, inverse_first, inverse_second, inverse_centre)` | the exact tide, α u1 + β u2 - u0, for inverse distances u |
| `tide_slope_far(share, first, second, centre)` | its derivative along a direction d in Y, -α p1 - β p2 + p0 |
| `tide_slope_pair(share, first, second)` | its derivative along d in q, α β (p2 - p1) |
| `potential_to_fourth_order(...)` | 1/R and the terms n = 2, 3, 4: a `@reduction` |

Here p = (d · r) / |r|^3 for each of the three vectors r = Y + β q, Y - α q and Y. The tide is per
G m3 (m1 + m2). The exact tide and its slopes take inverse distances and pulls and are linear in them, which
a theorem shows; so they hold for complex arguments too, part by part. The weights are given as data as well
as through `multipole`, for a caller that builds the polynomial in its own arithmetic.

`astronomy/three_body_secular` (extended). The averaged quadrupole, in a form that holds for two settings.
Its shape is

    Φ = 1 - 6 e^2 - 3 j^2 + 15 e_N^2,

for an inner orbit of eccentricity e, with j = sqrt(1 - e^2) cos i and e_N = e sin i sin ω, the tilt i and
the turn ω measured from an axis N. It is -8 times φ_Quad of Katz, Dong and Malhotra (2011), eq. 2. The mean
of (r / a)^2 P_2 of the angle between the separation and N over one inner orbit is Φ / 4 (Tremaine and Yavetz
2014, eqs. 16 and 17).

- A far body held still along N, at distance R, gives H = -G m3 a^2 Φ / (4 R^3) per unit of the pair's
  reduced mass, and Hamilton's equations in Delaunay's elements give η' = ε Φ_ω and ω' = -ε Φ_η, with
  ε = G m3 a^2 / (4 R^3 sqrt(G (m1 + m2) a)).
- A far body on a circle of radius a3 about N, averaged over its orbit too, gives H = +G m3 a^2 Φ / (8 a3^3),
  because the mean of P_2 over a circle is -1/2 of P_2 about its axis (Tremaine and Yavetz 2014, eq. 18; Kozai
  1962; Lidov 1962). Then η' = -κ Φ_ω and ω' = κ Φ_η, with κ = G m3 a^2 / (8 a3^3 sqrt(G (m1 + m2) a))
  (Holman, Touma and Tremaine 1997).

The shape is written in Kozai's elements η = sqrt(1 - e^2), h = η cos i and S = sin ω, and near a round orbit
in k = e cos ω and l = e sin ω, which keep their meaning at e = 0, where ω has none. Only squares enter, so
no root is needed. Its slopes in η, ω and h, and in k and l, are written out, with both motions.

`motion/mechanics` (extended). `pair_energy(strength, mass_a, mass_b, inverse_distance)`, the energy gravity
stores in one pair, -G m m' / d, and `motion_energy(mass, velocity)`, m |v|^2 / 2 from the velocity's
components. Both are linear in what scales them, which a theorem shows. `interacting_bodies` adds them up
for a group.

## Where each holds

- The multipole terms and the exact tide are Newton's potential and nothing else: point masses, slower than
  light, in weak gravity. The terms are exact terms of a series; a sum that stops is an approximation.
- `potential_to_fourth_order` holds when the far body is at least four times as far from the centre as the
  pair is wide. There each term is at most ρ^n / (4 |Y|), as |P_n| ≤ 1 and |ν c_n| ≤ α β (α^(n-1) + β^(n-1))
  ≤ 1/4, so the rest is at most (1/4) ρ^5 / (1 - ρ) with ρ = |q|/|Y| ≤ 1/4, at most 1/3072 of 1/|Y|, and the
  potential is at least 47/48 of 1/|Y|; so `within` is 1/2000. A sweep found the worst case at 8.2e-5, and
  at ρ = 1/3 still 3.8e-4: the edge is where the bound is shown, not where the sum fails.
- The one-orbit mean is exact for every closed Kepler orbit and every axis. Three squares are an orbit's
  only together: with j^2 = (1 - e^2) cos^2 i and e_N^2 = e^2 sin^2 i sin^2 ω, (1 - e^2) e_N^2 ≤
  e^2 (1 - e^2 - j^2), and the shape refuses numbers that break it. The energy of a body held still
  holds at quadrupole order, while the far body is far and the inner orbit changes slowly against one turn of
  it. The energy of a body on a circle needs the same, and an inner orbit that changes slowly against the
  outer one; the motion needs the inner body too light to count. The outer orbit is a circle: an eccentric
  one would change the unit by (1 - e3^2)^(-3/2) at this order, which is not checked.

## What each is checked against

- The weights against Legendre's polynomials: P_n(1) = 1 and P_n(0) as DLMF §18.6 gives them, for n up
  to 8, and P_2, P_3, P_4 term by term.
- c_2 = 1, c_3 = α - β, c_4 = 1 - 3 ν for every share, as Harrington (1968) and Naoz (2016) have them.
- On the line through the pair, where P_n = 1, the exact tide less its terms through n = 4 is the sum of two
  geometric tails, shown for every case.
- The tide and its slopes are linear, scaling and adding, for every case.
- On the line, the slopes are the tide's own derivatives, shown for every case with `change`; off the line,
  in three directions, a test shows the same. On the line the slope is also Newton's pull, `mechanics.gravity`.
- The reduction: the potential through n = 4 against the exact potential with roots, at six cases, one of
  them the worst of the sweep.
- The one-orbit mean against the mean of the pointwise quadrupole term of `far_body_tides` at 6 points of the
  orbit, and the energy on a circle against its mean at 6 by 4 points of both orbits: two `@reduction`s. The
  sums are exact for trigonometric polynomials of these degrees, so only the rounding of sines and cosines is
  left. The mean of P_2 over a circle, -1/2 of P_2 about its axis, is shown for every separation with an
  exact integral, in the tests, as it would add a fifth of a second to every check that uses the program.
- The slopes against the shape's own derivatives, for every case, with `change`.
- The orbiting motion against the published rates of ω and e (Holman, Touma and Tremaine 1997), for every
  case. A body held still at the distance a3 of the circle has the pace ε = 2 κ, and each of its rates is -2
  times the orbiting one.
- The near-round motion against the motion in elements sent through the chain rule, exactly at points where
  e, η, sin ω and cos ω are fractions.
- A round start and the most stretched orbit of Naoz (2016) eq. (20) lie on one level of the shape.
- For the Moon, in `solar_system`, which holds the Moon and takes the sidereal year from `orbits`: the
  perigee turns at (3/4) m^2 n at this order, with m the month over the year. It is seen to turn about twice
  as fast (Espenak, NASA GSFC: the anomalistic month). The program says so: the Sun is not far enough for the
  first order to be enough (Clairaut's problem). It is not in `three_body_secular`, as `orbits` would add
  about 11 s to every check of it.
- The energies of motion and of a pair against their scaling, for every case, and the pair's energy against
  the virial of two bodies on a circle.

## What it does not do

The averaged quadrupole is the test-particle limit for the motion; the octupole and the inner orbit's share
of the angular momentum (Naoz 2016) are not in it. Nothing here follows an averaged motion against the
unaveraged three bodies, and no bound on the rest of the series beyond the fourth term is proved.

## Sources

Kozai, AJ 67, 591 (1962). Lidov, Planet. Space Sci. 9, 719 (1962). Harrington, AJ 73, 190 (1968).
Murray and Dermott, *Solar System Dynamics* (1999), §6.3. Holman, Touma and Tremaine, Nature 386, 254 (1997).
Katz, Dong and Malhotra, PRL 107, 181101 (2011). Naoz, ARA&A 54, 441 (2016). Tremaine and Yavetz, Am. J.
Phys. 82, 769 (2014). NIST DLMF, chapter 18.
Espenak, *Eclipses and the Moon's Orbit*, NASA GSFC, registered in `foundations/sources` for the anomalistic
month.
