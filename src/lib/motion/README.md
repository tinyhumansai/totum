# motion

Classical motion for things much slower than light, plus relativistic energy and momentum: Newton's laws, bodies that interact or turn, oscillations and the friction that stops them, waves, chaos, orbits, and least action. It builds on `foundations` (`calculus`, `constants`, `simulation`, `spacetime`) and `bulk` (`fluids`, `statistical_mechanics`, `surfaces`). Inside the layer, `mechanics` comes first and the others build on it.

| Program | What it claims |
| --- | --- |
| [`bendixson_dulac`](bendixson_dulac.totum.py) | No path closes where the divergence of two rates keeps one sign, in a region made of half-planes (Bendixson and Dulac): shown with `no_closed_orbit` for prey and predators that crowd themselves, with the weight 1 / (x y), and for a spring with drag; refused where the divergence is zero or changes sign. |
| [`central_pulls`](central_pulls.totum.py) | Three bodies that pull along the line between each pair keep their total momentum and spin for ever, whatever the strengths, and their energy under gravity while no two meet. A planet with spin, an energy of at most E and a pull mu / d^2 stays beyond f from a fixed centre if 2 E f^2 + 2 mu f < h^2. One lemma is shared. |
| [`chaos`](chaos.totum.py) | Period doubling in the logistic map has the published Feigenbaum ratio, every cycle at r = 4 has exponent log 2, and tiny differences grow exponentially in a wide double pendulum but not in a gentle one.; the kicked rotor's standard map keeps area, and its resonances overlap at pi^2/4, 2.5 times the true chaos border 0.971635; and the Lorenz system, whose steady convection loses its stability at Lorenz's r = 470/19. |
| [`coupled_oscillators`](coupled_oscillators.totum.py) | Many oscillators that pull on each other's phase begin to lock at the coupling K_c = 2 / (pi g(0)) (Kuramoto); for a Lorentzian spread of half-width gamma, K_c = 2 gamma and the order parameter is sqrt(1 - 2 gamma / K), which solves the self-consistency integral. |
| [`fixed_energy_paths`](fixed_energy_paths.totum.py) | Maupertuis and Jacobi give the shape of a conservative path at fixed energy wherever E > V. Compare bounded path searches with Newton’s harmonic and Kepler arcs, and check Mercury’s elliptic shape against published apsides. |
| [`guided_motion`](guided_motion.totum.py) | D'Alembert's principle: along any shift the constraints allow, force minus mass times acceleration does no work. It solves the Atwood machine (also with a turning pulley), a block on a movable wedge, and the pendulum without their constraint forces, for every mass where it is algebra. Friction and a moved wire break it. |
| [`hamiltonian_motion`](hamiltonian_motion.totum.py) | Motion as points of place and momentum: a small patch of starts keeps its area for ever under every smooth energy, and shrinks with drag. The action of one bounded orbit is that same area, and it survives a slow change of the system, so the energy rises with the turn rate. Shown for every case, and compared with a loop of pendulums and a stretched spring followed step by step. |
| [`interacting_bodies`](interacting_bodies.totum.py) | Bodies that push and pull on each other, followed step by step; momentum is kept and the way back leads to the start. The energy of a group, body by body and pair by pair; two bodies on a circle store minus twice their energy of motion. |
| [`far_body_tides`](far_body_tides.totum.py) | The tide of a far body on a close pair, from Newton's potential in Jacobi's vectors: Legendre's terms in the dot products, how the masses weigh them (c_2 = 1, c_3 = alpha - beta, c_4 = 1 - 3 nu), the exact tide and its slopes from inverse distances, linear in them and tied to the tide on the line, and the potential through the fourth term held against the exact one. |
| [`invented_forces`](invented_forces.totum.py) | Two bodies under forces that nature does not have: what their motion must obey anyway, and which parts of a force give it a rhythm. Some proofs are by an AI, and no mathematician has reviewed them. |
| [`least_action`](least_action.totum.py) | Motion from one rule: paths of least action give Newton, inverse-square gravity, and conserved quantities. |
| [`mechanics`](mechanics.totum.py) | Motion, force, and gravity at low speed: Newton's laws, the energy of motion and the energy gravity stores in a pair, the ideal rocket equation, smooth oblique collisions, and the virial theorem for homogeneous potentials. |
| [`moving_bodies`](moving_bodies.totum.py) | Bodies in a world with a clock: each rule adds one push, and the pushes give where they are at any time, forwards or backwards. An estimate, as the clock moves in ticks. |
| [`orbital_closure`](orbital_closure.totum.py) | All bounded noncollision Kepler orbits and all planar isotropic harmonic orbits close. |
| [`rigid_bodies`](rigid_bodies.totum.py) | Inertia tensors, torque-free Euler equations, conservation of rotational energy and spatial angular momentum, and instability of steady spin about the intermediate axis. |
| [`orbits`](orbits.totum.py) | Orbits of a light body around a heavy one: Kepler's third law and equal areas. |
| [`collinear_orbits`](collinear_orbits.totum.py) | Three masses on a line that turn together and keep their shape (Euler): the pulls fit one turning exactly where Euler's quintic is zero, and for any three masses above zero there is one such ratio of gaps, shown with `root_between`. |
| [`nonlinear_waves`](nonlinear_waves.totum.py) | A KdV soliton, viscous Burgers front and bright nonlinear Schrodinger soliton checked by substitution, modulational instability, shear and buoyancy growth at a fluid interface, the sine-Gordon kink with its turn of charge and its energy of 8, and the first two conservation laws of the KdV flow. |
| [`oscillations`](oscillations.totum.py) | Springs and pendulums without friction: the small-pendulum period and where it stops holding, the three answers of a cubic spring to one push, and the pendulum a fast shake holds up. |
| [`rubbing`](rubbing.totum.py) | Dry friction, and swings with drag: when a block slides, the three kinds of damping and Q, the steady swing under a push, resonance, its lag and its width. Two measured pairs of metals. |
| [`relativity`](relativity.totum.py) | Energy and momentum at any speed, without gravity: mass and energy, Newtonian kinetic energy as the first-order coefficient in squared-speed scale, light aberration and Doppler shifts, the Thomas–Wigner rotation of perpendicular boosts, the threshold for two photons to make a pair, and the Doppler beaming of a blob's flux and flare. |
| [`shoaling_waves`](shoaling_waves.totum.py) | A long wave that climbs a slow slope or enters a narrowing channel grows as depth^(-1/4) and width^(-1/2) (Green's law), held against the stepped shallow water equations. It fails at a sudden step, where part of the wave is sent back. Ritter's dam break on a dry bed, checked against the shallow-water equations. |
| [`turning_bodies`](turning_bodies.totum.py) | A body's moment of inertia is its pieces added up, and it fixes torque, rolling, the precession of a fast top, the fictitious forces of a turning frame, and the turn of the Earth's flattening, axis, and Foucault pendulums. |
| [`waves`](waves.totum.py) | The wave equation with d'Alembert's solution for arbitrary twice continuously differentiable profiles, stationarity where both profile slopes vanish, phase and group speeds, string and pipe modes, water waves, impedance, reflection and transmission, sound intensity and level, Doppler shift and Mach cones. |

## How to check

```sh
uv run totum src/lib/motion
```

Library programs print nothing and have no `@main`. They are used by other programs with
`use("name")`, not run.
