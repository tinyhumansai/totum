"""The energy that holds nuclei together, and what fission and fusion release."""

# The speed of light turns a mass into an energy, by E = mc^2.
_c = use("constants").speed_of_light
_counting = use("counting")
_isotopes = use("isotopes")
_neutron = use("particles").neutron

# A hydrogen atom stands for each proton, so that the electrons of a neutral
# atom are counted on both sides.
_hydrogen = _isotopes.isotope(H, 1)

# Every isotope that does not decay, of every element.
_stable = [i for x in _isotopes.elements.values() for i in _isotopes.isotopes_of(x) if i.stable]


def binding_energy(isotope_):
    """The energy needed to take a nucleus apart, from the mass it lacks."""
    # The atom weighs less than its protons, neutrons and electrons weighed one
    # by one.
    parts = isotope_.protons * _hydrogen.mass + isotope_.neutrons * _neutron.mass
    return (parts - isotope_.mass) * _c**2


def binding_per_nucleon(isotope_):
    """The binding energy shared out over every proton and neutron."""
    return binding_energy(isotope_) / isotope_.mass_number


def energy_released(before, after):
    """The energy freed when nuclei change, from the mass that disappears.

    Each side is a list of isotopes and neutrons. Both sides must hold the same electrons.
    """
    return (sum(x.mass for x in before) - sum(x.mass for x in after)) * _c**2


def _root(x, n):
    """The n-th root of x, such as the cube root when n is 3."""
    return exp(log(x) / n)


# Rohlf, Modern Physics from alpha to Z0 (Wiley, 1994), liquid-drop mass formula.
_ROHLF = "J. W. Rohlf, Modern Physics from alpha to Z0 (1994), measured nuclear masses"
surface_coefficient = exact("17.8")
"""The surface coefficient in MeV, fitted to nuclear masses."""
coulomb_coefficient = exact("0.711")
"""The Coulomb coefficient in MeV, fitted to nuclear masses."""

_a, _z, _surface, _coulomb = (unknown(name) for name in ("A", "Z", "surface", "coulomb"))


def _surface_scaled(mass_number):
    """The positive surface cost in MeV multiplied by the radius factor A^(1/3)."""
    return surface_coefficient * mass_number


def _coulomb_scaled(protons):
    """The positive Coulomb cost in MeV multiplied by the radius factor A^(1/3)."""
    return coulomb_coefficient * protons * (protons - 1)


@law(over=(_a, _surface), fitted_on=_ROHLF)
def mass_formula_surface(mass_number, surface):
    """The mass formula's surface cost in MeV, multiplied by A^(1/3)."""
    return surface == _surface_scaled(mass_number)


@law(over=(_z, _coulomb), fitted_on=_ROHLF)
def mass_formula_coulomb(protons, coulomb):
    """The mass formula's Coulomb cost in MeV, multiplied by A^(1/3)."""
    return coulomb == _coulomb_scaled(protons)


def estimated_binding(protons, mass_number):
    """The binding energy from the semi-empirical mass formula, with Rohlf's coefficients.

    The volume, surface, Coulomb, asymmetry and pairing coefficients describe measured
    nuclear masses. They are empirical inputs. The comparison below assesses residuals
    against mass data and does not establish an independent prediction.

    It treats the nucleus as a drop of liquid: neighbours attract, the surface has fewer of
    them, protons repel, and equal and even numbers of protons and neutrons are favoured.
    """
    _counting.no_truth_values(protons=protons, mass_number=mass_number)
    a, z = mass_number, protons

    # Paired protons and paired neutrons bind more tightly: +1 when both counts
    # are even, -1 when both are odd, and 0 when the mass number is odd.
    evenness = {(0, 0): 1, (1, 1): -1}.get((z % 2, (a - z) % 2), 0)

    # Five terms, each in megaelectronvolts (MeV): the volume, which grows with
    # every nucleon; the surface, which goes as the area of the drop; the
    # repulsion of the protons; the cost of unequal numbers of protons and
    # neutrons; and the bonus for pairs.
    radius = _root(a, 3)
    megaelectronvolts = (
        exact("15.75") * a
        - (_surface_scaled(a) + _coulomb_scaled(z)) / radius
        - exact("23.7") * (a - 2 * z) ** 2 / a
        + exact("11.18") * evenness / sqrt(a)
    )
    return megaelectronvolts * quantity("1 MeV")


def _heavy(isotope_):
    """The nucleus has at least 40 protons and neutrons."""
    return isotope_.mass_number >= 40


@law(when=_heavy, fitted_on=_ROHLF)
def liquid_drop(isotope_):
    """A heavy nucleus is bound about as strongly as a drop of liquid would be.

    Approximate: within 2%, and within 1% above mass number 100, for all 2301 nuclides that
    have been weighed in this range. It misses the extra binding of full nuclear shells, which
    `shell_model` explains. Lighter nuclei with lopsided numbers can be far off.
    """
    # The binding from the measured mass, against the estimate from the formula.
    measured_ = binding_energy(isotope_)
    estimate = estimated_binding(isotope_.protons, isotope_.mass_number)
    return abs(measured_ - estimate) < measured_ * exact("0.02")


@theorem
def the_formula_fits_every_stable_heavy_isotope():
    """It also fits the worst cases among heavy unstable ones, tin-100 and tin-132."""
    # Tin-100 and tin-132 sit on full shells, where the drop misses the most.
    heavy = [i for i in _stable if liquid_drop.applies(i)]
    lopsided = [_isotopes.isotope(*x) for x in ((Sn, 100), (Sn, 132))]
    return len(heavy) > 100 and all(liquid_drop(i) for i in heavy + lopsided)


@theorem
def the_formula_does_not_cover_helium():
    """Helium-4 is far too light for the liquid drop, so the law refuses it."""
    return not liquid_drop.applies(_isotopes.isotope(He, 4))


@theorem
def nickel_62_is_bound_most_tightly():
    """Nickel-62 holds each nucleon tighter than any other stable nucleus does.

    So energy is freed by joining nuclei lighter than it, and by splitting
    heavier ones.
    """
    # Hydrogen-1 is a lone proton, with nothing to bind.
    nickel = binding_per_nucleon(_isotopes.isotope(Ni, 62))
    others = [i for i in _stable if i.name not in ("Ni-62", "H-1")]
    return all(binding_per_nucleon(i) < nickel for i in others)


@theorem
def helium_is_held_by_28_3_megaelectronvolts():
    """Pulling helium-4 apart into two protons and two neutrons takes 28.3 MeV.

    That is millions of times the few electronvolts of a chemical bond.
    """
    energy = binding_energy(_isotopes.isotope(He, 4))
    return abs(energy - quantity("28.296 MeV")) < quantity("0.001 MeV")


@theorem
def splitting_uranium_frees_about_173_megaelectronvolts():
    """Uranium-235 that takes in a neutron and splits frees about 173 MeV.

    It splits here into barium-141, krypton-92 and three neutrons, one of many
    ways it can.
    """
    fragments = [_isotopes.isotope(Ba, 141), _isotopes.isotope(Kr, 92), *[_neutron] * 3]
    energy = energy_released([_isotopes.isotope(U, 235), _neutron], fragments)
    return abs(energy - quantity("173.3 MeV")) < quantity("0.1 MeV")


@theorem
def joining_hydrogen_frees_17_6_megaelectronvolts():
    """Deuterium and tritium fuse into helium-4 and a neutron: 17.6 MeV."""
    fuel = [_isotopes.isotope(H, 2), _isotopes.isotope(H, 3)]
    energy = energy_released(fuel, [_isotopes.isotope(He, 4), _neutron])
    return abs(energy - quantity("17.59 MeV")) < quantity("0.01 MeV")
