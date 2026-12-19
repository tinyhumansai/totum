# motion

Classical motion for things much slower than light, plus relativistic energy and momentum: Newton's laws, bodies that interact or turn, oscillations and the friction that stops them, waves, chaos, orbits, and least action. It builds on `foundations` (`calculus`, `constants`, `simulation`, `spacetime`) and `bulk` (`fluids`, `statistical_mechanics`, `surfaces`). Inside the layer, `mechanics` comes first and the others build on it.

| Program | What it claims |
| --- | --- |
| [`bendixson_dulac`](bendixson_dulac.totum.py) | No path closes where the divergence of two rates keeps one sign, in a region made of half-planes (Bendixson and Dulac): shown with `no_closed_orbit` for prey and predators that crowd themselves, with the weight 1 / (x y), and for a spring with drag; refused where the divergence is zero or changes sign. |
| [`central_pulls`](central_pulls.totum.py) | Three bodies that pull along the line between each pair keep their total momentum and spin for ever, whatever the strengths, and their energy under gravity while no two meet. A planet with spin, an energy of at most E and a pull mu / d^2 stays beyond f from a fixed centre if 2 E f^2 + 2 mu f < h^2. One lemma is shared. |
| [`chaos`](chaos.totum.py) | Period doubling in the logistic map has the published Feigenbaum ratio, every cycle at r = 4 has exponent log 2, and tiny differences grow exponentially in a wide double pendulum but not in a gentle one. |
| [`fixed_energy_paths`](fixed_energy_paths.totum.py) | Maupertuis and Jacobi give the shape of a conservative path at fixed energy wherever E > V. Compare bounded path searches with Newton’s harmonic and Kepler arcs, and check Mercury’s elliptic shape against published apsides. |
| [`guided_motion`](guided_motion.totum.py) | D'Alembert's principle: along any shift the constraints allow, force minus mass times acceleration does no work. It solves the Atwood machine (also with a turning pulley), a block on a movable wedge, and the pendulum without their constraint forces, for every mass where it is algebra. Friction and a moved wire break it. |
| [`hamiltonian_motion`](hamiltonian_motion.totum.py) | Motion as points of place and momentum: a small patch of starts keeps its area for ever under every smooth energy, and shrinks with drag. Shown for every case, and compared with a loop of pendulums followed step by step. |
| [`interacting_bodies`](interacting_bodies.totum.py) | Bodies that push and pull on each other, followed step by step; momentum is kept and the way back leads to the start. |
| [`invented_forces`](invented_forces.totum.py) | Two bodies under forces that nature does not have: what their motion must obey anyway, and which parts of a force give it a rhythm. Some proofs are by an AI, and no mathematician has reviewed them. |
| [`least_action`](least_action.totum.py) | Motion from one rule: paths of least action give Newton, inverse-square gravity, and conserved quantities. |
| [`mechanics`](mechanics.totum.py) | Motion, force, and gravity at low speed: Newton's laws, the ideal rocket equation, smooth oblique collisions, and the virial theorem for homogeneous potentials. |
| [`moving_bodies`](moving_bodies.totum.py) | Bodies in a world with a clock: each rule adds one push, and the pushes give where they are at any time, forwards or backwards. An estimate, as the clock moves in ticks. |
| [`orbital_closure`](orbital_closure.totum.py) | All bounded noncollision Kepler orbits and all planar isotropic harmonic orbits close. |
| [`rigid_bodies`](rigid_bodies.totum.py) | Inertia tensors, torque-free Euler equations, conservation of rotational energy and spatial angular momentum, and instability of steady spin about the intermediate axis. |
| [`orbits`](orbits.totum.py) | Orbits of a light body around a heavy one: Kepler's third law and equal areas. |
| [`collinear_orbits`](collinear_orbits.totum.py) | Three masses on a line that turn together and keep their shape (Euler): the pulls fit one turning exactly where Euler's quintic is zero, and for any three masses above zero there is one such ratio of gaps, shown with `root_between`. |
| [`nonlinear_waves`](nonlinear_waves.totum.py) | A KdV soliton and viscous Burgers front checked by substitution, and shear and buoyancy growth at a fluid interface. |
| [`oscillations`](oscillations.totum.py) | Springs and pendulums without friction: the small-pendulum period and where it stops holding. |
| [`rubbing`](rubbing.totum.py) | Dry friction, and swings with drag: when a block slides, the three kinds of damping and Q, the steady swing under a push, resonance, its lag and its width. Two measured pairs of metals. |
| [`relativity`](relativity.totum.py) | Energy and momentum at any speed, without gravity: mass and energy, light aberration and Doppler shifts, and the Thomas–Wigner rotation of perpendicular boosts. |
| [`shoaling_waves`](shoaling_waves.totum.py) | A long wave that climbs a slow slope or enters a narrowing channel grows as depth^(-1/4) and width^(-1/2) (Green's law), held against the stepped shallow water equations. It fails at a sudden step, where part of the wave is sent back. |
| [`turning_bodies`](turning_bodies.totum.py) | A body's moment of inertia is its pieces added up, and it fixes torque, rolling, the precession of a fast top, the fictitious forces of a turning frame, and the turn of the Earth's flattening, axis, and Foucault pendulums. |
| [`waves`](waves.totum.py) | The wave equation, phase and group speeds, string and pipe modes, water waves, impedance, reflection and transmission, sound intensity and level, Doppler shift and Mach cones. |

## How to check

```sh
uv run totum src/lib/motion
```

Library programs print nothing and have no `@main`. They are used by other programs with
`use("name")`, not run.
