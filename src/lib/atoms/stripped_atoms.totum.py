"""Sommerfeld-Kossel displacement in sodium and its isoelectronic ions.

Na I, Mg II, Al III and Si IV each have a closed neon core and one valence electron.
The 3s, 3p, 3d, 4s, 4p, 4d and 4f configurations share their LSJ labels, with
different splittings and some changes of order. The Coulomb model uses the charge
of the core, 1 through 4, and predicts square-charge scaling of binding wavenumbers.
"""

from totum import *

use("sources")
_terms = use("atomic_terms")
_hydrogen = use("hydrogen")
_constants = use("constants")
_hc = _constants.planck * _constants.speed_of_light
_unit = quantity("1 cm^-1")
_orbitals = {"3s": 0, "3p": 1, "3d": 2, "4s": 0, "4p": 1, "4d": 2, "4f": 3}
_names = ("Na I", "Mg II", "Al III", "Si IV", "P V")


def _read(name):
    table = read_nist_levels(
        f"stripped_atoms_data/{name.replace(' ', '_')}.csv", "nist-asd-5.12", allow_rounding=True
    )
    (limit,) = (row["Level"] for row in table.rows if row["Term"] == "Limit")
    return {
        (row["Configuration"].removeprefix("2p6."), row["Term"], exact(row["J"])): (
            limit - row["Level"]
        )
        for row in table.rows
        if row["Term"] != "Limit"
    }


_bindings = {name: _read(name) for name in _names}


def binding_ladder(name):
    """Give a fresh mapping from (valence configuration, term, J) to binding wavenumber."""
    if not isinstance(name, str) or name not in _bindings:
        raise ChemError(f"choose a spectrum from {', '.join(_names)}")
    return dict(_bindings[name])


def _positive_wavenumber(value):
    return isinstance(value, Quantity) and value.dimension == _unit.dimension and value.least > 0


def _positive_number(value):
    return (
        isinstance(value, (int, type(exact("1/2")))) and not isinstance(value, bool) and value > 0
    )


def _ladder(values):
    return (
        isinstance(values, dict)
        and bool(values)
        and all(_positive_wavenumber(value) for value in values.values())
    )


def _order(left, right):
    separation = left - right
    if separation.least > 0:
        return 1
    return -1 if separation.most < 0 else 0


def compare_ladders(reference, observed, scale):
    """Compare dictionaries of labeled positive binding wavenumbers at a given positive scale.

    Return missing and extra labels, reversed and unresolved pairs, and the signed relative
    residual at every common label, observed / (scale * reference) - 1.
    A pair is unresolved if the order in either ladder is unknown or tied within its bounds.
    """
    if not _ladder(reference) or not _ladder(observed):
        raise ChemError("give two nonempty dictionaries of positive binding wavenumbers")
    if not _positive_number(scale):
        raise ChemError("give a positive exact scale")
    common = [label for label in reference if label in observed]
    reversed_pairs, unresolved = [], []
    for index, left in enumerate(common):
        for right in common[index + 1 :]:
            old = _order(reference[left], reference[right])
            new = _order(observed[left], observed[right])
            if not old or not new:
                unresolved.append((left, right))
            elif old != new:
                reversed_pairs.append((left, right))
    residuals = {label: observed[label] / (scale * reference[label]) - 1 for label in common}
    missing = reference.keys() - observed.keys()
    extra = observed.keys() - reference.keys()
    return missing, extra, reversed_pairs, unresolved, residuals


def _one_valence(configuration, charge, ladder):
    """A listed 3s through 4f configuration of a sodium-like spectrum with core charge 1 to 4."""
    return (
        isinstance(configuration, str)
        and configuration in _orbitals
        and type(charge) is int
        and 1 <= charge <= 4
        and _ladder(ladder)
    )


@law(when=_one_valence)
def displaced_levels(configuration, charge, ladder):
    """A listed 3s through 4f configuration of a sodium-like spectrum with core charge 1 to 4.

    Its closed neon core and single valence electron give the same LSJ labels as neutral
    sodium. This is exact in LS coupling for the given configuration. The pattern here is
    the set of labels. The observed order can change, for example 3d drops below 4s in
    Al III and Si IV. Configurations with an open core are outside this model.
    """
    orbital = _orbitals[configuration]
    expected = {
        (configuration, f"{int(2 * spin + 1)}{'SPDF'[angular]}{'*' if parity == -1 else ''}", j)
        for angular, spin, j, parity, _ in _terms.ls_levels([(0, 2), (0, 2), (1, 6), (orbital, 1)])
    }
    return {
        label for label in ladder if isinstance(label, tuple) and label[0:1] == (configuration,)
    } == expected


_q, _n = unknown("core_charge"), unknown("n")
_r, _ion, _reference = unknown("R", "J"), unknown("ion", "J"), unknown("reference", "J")


def _scaling_range(charge, n, scale, ion, reference):
    """The core charge and Rydberg energy are positive, and n is at least one."""
    return charge > 0, scale > 0, n >= 1


@law(
    when=_scaling_range,
    over=(_q, _n, _r, _ion, _reference),
    from_=[
        (_hydrogen.coulomb_level, (_n, _q, _r, _ion)),
        (_hydrogen.coulomb_level, (_n, 1, _r, _reference)),
    ],
    example=[
        _q == 2,
        _n == 3,
        _r == quantity("9 J"),
        _ion == quantity("-4 J"),
        _reference == quantity("-1 J"),
    ],
    agreement=True,
)
def coulomb_charge_scaling(charge, n, scale, ion, reference):
    """The core charge and Rydberg energy are positive, and n is at least one.

    At fixed n and Rydberg scale, the nonrelativistic Coulomb energy is the
    unit-charge energy times the core charge squared.
    """
    return ion, charge**2 * reference


@theorem
def coulomb_charge_scaling_applies_to_bound_levels():
    """The model scales at arbitrary n and stops at zero charge."""
    r = quantity("9 J")
    return coulomb_charge_scaling(
        2, 3, r, -4 * r / 9, -r / 9
    ) and not coulomb_charge_scaling.applies(0, 3, r, 0 * r, -r / 9)


def _outside_the_core(charge, n, orbital, observed):
    """The core charge is 1 to 4, the level is 3d or 4f, and its binding wavenumber is positive."""
    return (
        type(charge) is int
        and 1 <= charge <= 4
        and type(n) is int
        and type(orbital) is int
        and (n, orbital) in ((3, 2), (4, 3))
        and _positive_wavenumber(observed)
    )


def _coulomb_binding(charge, n):
    return -_hydrogen.coulomb_energy(n, charge, _hydrogen.rydberg_energy) / _hc


@law(when=_outside_the_core)
def hydrogen_like_outside_the_core(charge, n, orbital, observed):
    """The core charge is 1 to 4, the level is 3d or 4f, and its binding wavenumber is positive.

    At fixed n the Coulomb prediction grows exactly as the square of the effective charge.
    Use ion charge plus one for a sodium-like ion. For the NIST term centers the prediction
    is within 5% for 3d and 0.5% for 4f, relative to the prediction. The fixed-nucleus model
    omits reduced mass, core penetration, core polarization and fine structure.
    """
    tolerance = exact("0.05") if orbital == 2 else exact("0.005")
    return abs(binding_residual(charge, n, observed)) < tolerance


def binding_residual(charge, n, observed):
    """Give observed / Coulomb binding - 1 at a positive integer charge and principal number."""
    if type(charge) is not int or charge < 1 or type(n) is not int or n < 1:
        raise ChemError("give positive whole numbers for the core charge and n")
    if not _positive_wavenumber(observed):
        raise ChemError("give a positive binding wavenumber")
    return observed / _coulomb_binding(charge, n) - 1


def _term_center(ladder, configuration):
    components = [
        (2 * j + 1, level) for (name, _, j), level in ladder.items() if name == configuration
    ]
    return sum(weight * level for weight, level in components) / sum(
        weight for weight, _ in components
    )


@theorem
def sodium_like_levels_keep_their_terms_even_where_the_order_changes():
    """All 12 labels match. Mg II reverses no resolved pair, Al III and Si IV each reverse two.

    Na I 4f has unresolved fine structure at the reported precision. Compared with Na I
    scaled by charge squared, the largest relative binding misses are at 3s. Mg II, Al III
    and Si IV are lower there by 26.9%, 38.5% and 45.1%, respectively.
    """
    sodium = binding_ladder("Na I")
    if not all(displaced_levels(config, 1, sodium) for config in _orbitals):
        return False
    expected = ((0, "0.268", "0.270"), (2, "0.384", "0.386"), (2, "0.450", "0.452"))
    ground = ("3s", "2S", exact("1/2"))
    for charge, (name, (reversals, low, high)) in enumerate(
        zip(_names[1:4], expected, strict=True), 2
    ):
        ladder = binding_ladder(name)
        missing, extra, reversed_pairs, unresolved, residuals = compare_ladders(
            sodium, ladder, charge**2
        )
        ground_miss = -residuals[ground]
        if (
            missing
            or extra
            or len(reversed_pairs) != reversals
            or len(unresolved) != 1
            or not exact(low) < ground_miss < exact(high)
            or not all(
                abs(miss) < ground_miss for label, miss in residuals.items() if label != ground
            )
            or not all(
                ladder[ground] - ladder[label] > sodium[ground] - sodium[label]
                for label in sodium
                if label != ground
            )
            or not all(displaced_levels(config, charge, ladder) for config in _orbitals)
        ):
            return False
    return not displaced_levels.applies("5s", 1, sodium)


@theorem
def nist_d_and_f_centers_test_the_unfitted_coulomb_model():
    """The term centers test the model independently.

    Outside the charge range, P V 3d exceeds 5% while its 4f center stays within 0.3%.
    """
    for charge, name in enumerate(_names[:4], 1):
        ladder = binding_ladder(name)
        for n, orbital, config in ((3, 2, "3d"), (4, 3, "4f")):
            observed = _term_center(ladder, config)
            if not hydrogen_like_outside_the_core(charge, n, orbital, observed):
                return False
    phosphorus = binding_ladder("P V")
    beyond = _term_center(phosphorus, "3d")
    return (
        not hydrogen_like_outside_the_core.applies(5, 3, 2, beyond)
        and exact("0.05") < binding_residual(5, 3, beyond) < exact("0.052")
        and abs(binding_residual(5, 4, _term_center(phosphorus, "4f"))) < exact("0.003")
        and not hydrogen_like_outside_the_core.applies(
            1, 3, 0, binding_ladder("Na I")[("3s", "2S", exact("1/2"))]
        )
    )
