"""An abstract population governed by the logistic law approaches its carrying capacity."""

populations = use("populations")
x = unknown("population")
capacity = unknown("capacity", above=0)
lower = unknown("lower", above=0)
growth = unknown("growth", "s^-1", above=0)
margin = unknown("margin", above=0)


@theorem
def the_population_approaches_capacity():
    """Every start from the positive lower bound up to capacity approaches capacity."""
    return settles_at(
        x,
        [(x, populations.logistic_rate(x, capacity, growth))],
        at=[(x, capacity)],
        within=margin,
        lyapunov=(capacity - x) ** 2,
        box=[(x, lower, capacity)],
        always=[x > 0, x < capacity],
        never_falls=[x >= lower],
        example=[x == 2, lower == 1, capacity == 3, growth == quantity("1 s^-1")],
    )


# Prints:
#
#     Logistic growth approaches carrying capacity.
@main
def logistic_growth():
    """Report the conclusion checked for the logistic model."""
    print("Logistic growth approaches carrying capacity.")
