"""Derive the linear vacuum wave equation and its two polarizations.

Start with flat spacetime plus a symmetric ripple, g = η + εh, in units G = c = 1.
The library compares the first-order Riemann tensor with exact Curvature and
checks the Ricci and Einstein coefficients using the factored curvature.

A coordinate shift changes the divergence D of the trace-reversed ripple by
-□ξ. A supplied shift satisfying □ξ = D at an event makes D zero there. In
Lorenz gauge D vanishes throughout a neighborhood. Its first derivatives then
vanish, so the linear Einstein tensor is -□h̄/2 and vacuum gives □h̄ = 0.
For a nonconstant cosine mode with nonzero amplitude the wave covector is null,
giving speed c. Residual gauge and the Lorenz constraints leave plus and cross.

The checker proves pointwise mass and dipole balances for symmetric stress.
For a conserved source that vanishes on the boundary of a fixed spatial box
throughout the time interval, integrating the balances gives constant mass and
zero mass-dipole acceleration. Thus there is no mass monopole or dipole radiation
at this order. The box integration is a divergence-theorem argument outside the
checker. The radiated power requires a separate retarded-field calculation.
"""

_gravity = use("einstein_equations")
_linear = use("linear_gravity")

assert _linear.exact_riemann_has_the_linear_curvature_of_every_ripple()
assert _linear.exact_contractions_have_the_linear_curvature_of_every_ripple()
assert _linear.a_supplied_gauge_solution_reaches_lorenz_gauge()
assert _linear.lorenz_gauge_turns_einsteins_equations_into_the_wave_equation()
assert _linear.a_cosine_plane_wave_reduces_the_lorenz_and_vacuum_equations()
assert _linear.a_vacuum_plane_wave_has_a_null_wave_vector()
assert _linear.a_null_sine_shift_is_residual_gauge()
assert _linear.a_null_plane_wave_has_exactly_two_polarizations()

# Conservation follows from the first-order Einstein equation and Bianchi identity.
assert _linear.linearised_bianchi_identity_holds_for_every_ripple()
assert _linear.source_mass_and_dipole_divergence_identities()


@theorem
def a_plus_ripple_is_a_vacuum_wave():
    """Check a plus mode with phase t - z and nonzero first-order tidal curvature."""
    event = tuple(unknown(axis) for axis in ("t", "x", "y", "z"))
    plus = [[0, 0, 0, 0], [0, 1, 0, 0], [0, 0, -1, 0], [0, 0, 0, 0]]
    ripple = _linear.vacuum_plane_wave(plus, (1, 0, 0, -1))
    curvature = _linear.linear_curvature(ripple, event)
    # A nonzero Riemann component at the origin distinguishes it from pure gauge.
    tidal = curvature.riemann[0][1][0][1]
    t, _, _, z = event
    return _gravity.empty_space(curvature) and show(2 * tidal == cos(t - z))


# Prints:
#
#     Lorenz-gauge vacuum ripples obey a wave equation at speed c.
#     The two polarizations are plus and cross.
#     A conserved source balances its mass and dipole at each event; integrated over a box
#     (not checked here), no monopole or dipole radiation follows at this order.
@main
def predict_gravitational_waves():
    """Report the vacuum wave and the first two source moments."""
    print("Lorenz-gauge vacuum ripples obey a wave equation at speed c.")
    print("The two polarizations are plus and cross.")
    print("A conserved source balances its mass and dipole at each event; integrated over a box")
    print("(not checked here), no monopole or dipole radiation follows at this order.")
