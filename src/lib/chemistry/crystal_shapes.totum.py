"""Crystal planes, their measured angles, and the forms and sizes of salts."""

_sources = use("sources")
_METRE = quantity("1 m")
_DIMENSIONLESS = pi.dimension
_RATIONAL = type(exact(1))


def _length(value):
    """Whether the entire length is above zero."""
    return isinstance(value, Quantity) and value.dimension == _METRE.dimension and value.least > 0


def _scalar(value):
    """Whether a value is a real dimensionless number."""
    return (
        type(value) is int
        or isinstance(value, _RATIONAL)
        or (isinstance(value, Quantity) and value.dimension == _DIMENSIONLESS)
    )


def _magnitude_bound(value):
    """The largest possible magnitude of a dimensionless scalar."""
    return abs(value.value) + value.error if isinstance(value, Quantity) else abs(value)


def _indices(face):
    """Return the nonzero integer covector of a face."""
    if (
        not isinstance(face, tuple)
        or len(face) != 3
        or not all(type(index) is int for index in face)
        or not any(face)
    ):
        raise ChemError("a face needs three whole indices with at least one nonzero index")
    return vector(*face)


def _cell_metric(cell):
    """Return edges, the direction Gram matrix, its adjugate, and its determinant."""
    if not isinstance(cell, tuple) or len(cell) != 6:
        raise ChemError("a cell needs (a, b, c, cos(alpha), cos(beta), cos(gamma))")
    a, b, c, alpha, beta, gamma = cell
    if not all(map(_length, (a, b, c))):
        raise ChemError("cell edges must be lengths above zero")
    if not all(_scalar(x) and _magnitude_bound(x) < 1 for x in (alpha, beta, gamma)):
        raise ChemError("cell angle cosines must be dimensionless and strictly between -1 and 1")
    # For the direction matrix the leading minors are 1, 1 - gamma², and det(G).
    x, y, z = point(1, gamma, beta), point(gamma, 1, alpha), point(beta, alpha, 1)
    yz = cross(y, z)
    determinant = dot(x, yz)
    lower = determinant.least if isinstance(determinant, Quantity) else determinant
    if lower <= 0:
        raise ChemError("cell angle cosines must give a positive definite Gram matrix")
    return (a, b, c), matrix(x, y, z), matrix(yz, cross(z, x), cross(x, y)), determinant


def axis_intercepts(face, level=1):
    """Return signed intercepts in basis units for h*x + k*y + l*z = level.

    The level is an exact nonzero rational number. None marks a parallel axis. Choose a
    parallel plane away from the origin (by default level 1) to describe a face orientation.
    """
    indices = _indices(face)
    if not (type(level) is int or isinstance(level, _RATIONAL)) or not level:
        raise ChemError("the plane level must be an exact nonzero rational number")
    return tuple(exact(level) / index if index else None for index in indices)


def plane_spacing(cell, face):
    """Return the spacing between successive integer levels of the given Miller indices."""
    indices = _indices(face)
    edges, _, adjugate, determinant = _cell_metric(cell)
    p = vector(*(index / edge for index, edge in zip(indices, edges, strict=True)))
    return sqrt(determinant / dot(p, adjugate @ p))


def _face_products(cell, first, second):
    """Return the signed dot product and squared cross product of scaled normals."""
    p, q = _indices(first), _indices(second)
    (a, b, c), metric, adjugate, determinant = _cell_metric(cell)
    pq = cross(p, q)
    if not any(pq):
        return exact(1) if dot(p, q) > 0 else exact(-1), exact(0)

    # Remove the common length scale before computing angles. The adjugate
    # of the direction metric is proportional to the reciprocal metric.
    b_scale = 1 if a is b else a / b
    c_scale = 1 if a is c else a / c
    left = vector(p[0], p[1] * b_scale, p[2] * c_scale)
    right = vector(q[0], q[1] * b_scale, q[2] * c_scale)
    # Transform the exact integer cross product before introducing uncertainties.
    # The adjugate of adj(G) is det(G) G, giving the squared sine numerator.
    area = vector(pq[0] * b_scale * c_scale, pq[1] * c_scale, pq[2] * b_scale)
    return dot(left, adjugate @ right), determinant * dot(area, metric @ area)


def face_cosine(cell, first, second):
    """Return the cosine between outward normals, using the reciprocal cell metric.

    The cell is (a, b, c, cos(alpha), cos(beta), cos(gamma)). Alpha is between b and c,
    beta between a and c, and gamma between a and b. This works in every crystal system.
    """
    product, area_squared = _face_products(cell, first, second)
    return product / sqrt(product**2 + area_squared)


def face_angle(cell, first, second):
    """Return the angle between outward normals in turns, between zero and one half.

    Parallel, perpendicular, and the familiar 30, 45, and 60 degree angles and their
    supplements give exact fractions when the cell establishes them exactly.
    Other angles carry a numerical bound, including any propagated cell uncertainty.
    """
    product, area_squared = _face_products(cell, first, second)
    if isinstance(area_squared, _RATIONAL) and area_squared == 0:
        return exact(0) if product > 0 else exact("1/2")
    cosine_squared = product**2 / (product**2 + area_squared)
    if not isinstance(cosine_squared, Quantity) or cosine_squared.ball is None:
        if cosine_squared == 0:
            return exact("1/4")
        special = (
            (exact("1/4"), exact("1/6")),
            (exact("1/2"), exact("1/8")),
            (exact("3/4"), exact("1/12")),
        )
        for squared, angle in special:
            if cosine_squared == squared:
                return angle if product > 0 else exact("1/2") - angle

    # Near parallel normals use the reciprocal ratio so atan's argument stays small.
    sine = sqrt(area_squared)
    dot_bound = product if isinstance(product, Quantity) else Quantity(product)
    if dot_bound.least > sine.most:
        return atan(sine / product) / (2 * pi)
    if -dot_bound.most > sine.most:
        return exact("1/2") - atan(sine / -product) / (2 * pi)
    return exact("1/4") - atan(product / sine) / (2 * pi)


def _miller_faces(face, level):
    """A nonzero integer triple and an exact nonzero rational plane level."""
    try:
        axis_intercepts(face, level)
    except ChemError:
        return False
    return True


@law(when=_miller_faces)
def hauy(face, level):
    """The finite axis intercepts of a lattice plane away from the origin are rational.

    Two independent lattice translations in the plane have integer coordinates in a
    lattice basis. Their cross product in those coordinates is a nonzero integer
    covector. A lattice point in the plane gives an integer level by taking its dot
    product with that covector. Each finite intercept is the level divided by the
    corresponding index. Their ratios are rational as well. The proof works in any
    lattice basis and covers parallel axes. A plane through the origin gives the
    same orientation by taking a parallel plane of nonzero level.
    """
    return all(x is None or isinstance(x, _RATIONAL) for x in axis_intercepts(face, level))


@theorem
def lattice_directions_give_universal_rational_intercepts():
    """Certify the covector, arbitrary translation, and axis identities in lattice coordinates."""
    u = vector(*(unknown(name) for name in ("u1", "u2", "u3")))
    v = vector(*(unknown(name) for name in ("v1", "v2", "v3")))
    p = vector(*(unknown(name) for name in ("p1", "p2", "p3")))
    s, t = unknown("s"), unknown("t")
    normal = cross(u, v)
    level = dot(normal, p)
    show(dot(normal, p + s * u + t * v) == level)

    # This identity applies to every axis, including those of index zero.
    index, coordinate, offset = unknown("index"), unknown("coordinate"), unknown("offset")
    show(dot(vector(index, u[0], v[0]), vector(coordinate, 0, 0)) == index * coordinate)
    with given(index != 0):
        show(index * (offset / index) == offset)
    other_index = unknown("other index")
    with given(index != 0, other_index != 0, offset != 0):
        show((offset / index) / (offset / other_index) == other_index / index)
    with given(index == 0, offset != 0):
        show(index * coordinate - offset == -offset)
    return hauy((2, -3, 0), 1) and not hauy.applies((0, 0, 0), 1)


def _hexagonal_cell(a, c):
    """Use the hexagonal setting of the trigonal quartz and calcite cells."""
    return a, a, c, 0, 0, exact("-1/2")


@theorem
def calcite_cleavage_matches_a_goniometer_reading():
    """Calcite's cell gives about 74° 57 arcminutes. Wright read 74° 55 arcminutes at 30 °C.

    The Handbook of Mineralogy calcite sheet supplies a and c from diffraction. The
    structural hexagonal cell uses {10-14} for the morphological cleavage {10-11}.
    Wright's 1913 report, also printed in Carnegie Year Book 12 under his goniometer
    furnace, measures the cleavage rhomb optically. It shares the mineral and face
    assignment with the prediction. The measurements use separate specimens, and
    the Handbook gives no temperature for these cell constants. The angle's standard
    uncertainty is assumed to be one arcminute, giving a three-arcminute bound.
    """
    a = measured("4.9896(2)e-10 m", "handbook-of-mineralogy", sample="calcite")
    c = measured("17.0610(11)e-10 m", "handbook-of-mineralogy", sample="calcite")
    observed = (
        measured("4495(1)", "wright-goniometer-1913", temperature=quantity("303.15 K")) / 21600
    )
    cell = _hexagonal_cell(a, c)
    prediction = face_angle(cell, (1, 0, 4), (-1, 1, 4))
    return agrees(prediction, observed, within=exact("1/3600")) and not agrees(
        face_angle(cell, (1, 0, 4), (0, 1, 4)), observed
    )


@theorem
def quartz_r_faces_match_the_historical_angle():
    """The quartz diffraction cell gives the historical angle of 85° 46 arcminutes between r faces.

    The Handbook of Mineralogy quartz sheet gives a and c. The angle is from the 1911
    Britannica entry on quartz, before the diffraction cell. The entry gives neither
    an instrument nor its uncertainty. Its value may share the historical axial ratio
    from morphological measurements. Use the same assumed standard uncertainty of
    one arcminute as the calcite reading.
    """
    a = measured("4.9135(4)e-10 m", "handbook-of-mineralogy", sample="quartz")
    c = measured("5.4050(2)e-10 m", "handbook-of-mineralogy", sample="quartz")
    observed = measured("5146(1)", "britannica-quartz-1911") / 21600
    return agrees(
        face_angle(_hexagonal_cell(a, c), (1, 0, 1), (-1, 1, 1)), observed, within=exact("1/3600")
    )


# Shannon (1976), Table 1, https://doi.org/10.1107/S0567739476001551.
# Use effective ionic radii in pm at a common reference coordination of six
# (high-spin Fe²⁺ and Mn²⁺), including when the actual salt coordination differs.
_RADII = {
    "Mg": 72, "Zn": 74, "Fe": 78, "Mn": 83, "Ca": 100, "Sr": 118, "Pb": 119, "Ba": 135,
    "Na": 102, "K": 138, "Rb": 152, "Cs": 167,
}  # fmt: skip

# The names point to the Handbook sheets at https://www.handbookofmineralogy.org/pdfs/
# and the COD entries at https://www.crystallography.net/cod/. Form labels group
# the stated structure types, with CaCO3 in both documented families.
_SALTS = {
    "MgCO3": ("Mg", "CO3", ("calcite",)),  # magnesite.pdf
    "ZnCO3": ("Zn", "CO3", ("calcite",)),  # smithsonite.pdf
    "FeCO3": ("Fe", "CO3", ("calcite",)),  # siderite.pdf
    "MnCO3": ("Mn", "CO3", ("calcite",)),  # rhodochrosite.pdf
    "CaCO3": ("Ca", "CO3", ("calcite", "aragonite")),  # calcite.pdf, aragonite.pdf
    "SrCO3": ("Sr", "CO3", ("aragonite",)),  # strontianite.pdf
    "PbCO3": ("Pb", "CO3", ("aragonite",)),  # cerussite.pdf
    "BaCO3": ("Ba", "CO3", ("aragonite",)),  # witherite.pdf
    "NaNO3": ("Na", "NO3", ("calcite",)),  # nitratine.pdf
    "KNO3": ("K", "NO3", ("aragonite",)),  # niter.pdf
    "BaSO4": ("Ba", "SO4", ("barite",)),  # baryte.pdf
    "SrSO4": ("Sr", "SO4", ("barite",)),  # celestine.pdf
    "PbSO4": ("Pb", "SO4", ("barite",)),  # anglesite.pdf
    "CaSO4": ("Ca", "SO4", ("anhydrite",)),  # anhydrite.pdf
    "NaCl": ("Na", "Cl", ("rock salt",)),  # halite.pdf
    "KCl": ("K", "Cl", ("rock salt",)),  # sylvite.pdf
    "RbCl": ("Rb", "Cl", ("rock salt",)),  # Ahtee 1969, COD 9009736
    "CsCl": ("Cs", "Cl", ("caesium chloride",)),  # Ahtee 1969, COD 9009743
}


def _like_salts(first, second):
    """Two different listed salts with the same anion and cation radii within 15% of the smaller."""
    if (
        not isinstance(first, str)
        or not isinstance(second, str)
        or first not in _SALTS
        or second not in _SALTS
        or first == second
    ):
        return False
    c1, x1, _ = _SALTS[first]
    c2, x2, _ = _SALTS[second]
    r1, r2 = _RADII[c1], _RADII[c2]
    return x1 == x2 and abs(r1 - r2) * 100 <= min(r1, r2) * 15


@law(when=_like_salts)
def mitscherlich(first, second):
    """Like salts tend to share a crystal form. In this set, 12 of 13 pairs do.

    The one exception is rubidium chloride with caesium chloride. Compare different listed
    salts of the same anion whose reference cation radii are within 15% of the smaller,
    using a symmetric reading of Goldschmidt's size criterion. A polymorph counts if
    either salt has that form among its listed structures. The tally describes these
    selected materials. Use isomorphism_tally() for the count and the failed pairs.
    """
    return not set(_SALTS[first][2]).isdisjoint(_SALTS[second][2])


def isomorphism_tally():
    """Return the number sharing a form, the total in range, and the pairs with no shared form."""
    names = tuple(_SALTS)
    total, failures = 0, []
    for i, first in enumerate(names):
        for second in names[i + 1 :]:
            if _like_salts(first, second):
                total += 1
                if not mitscherlich(first, second):
                    failures.append((first, second))
    return total - len(failures), total, tuple(failures)


@theorem
def the_isomorphism_tally_names_its_exception():
    """Within the 15% size criterion, 12 pairs share a form and RbCl/CsCl does not."""
    return isomorphism_tally() == (12, 13, (("RbCl", "CsCl"),)) and not mitscherlich.applies(
        "NaCl", "KCl"
    )


def _small_mismatch(share, first, second, mixed):
    """An interior mole fraction and positive cubic edges of one form, with end-member
    mismatch below 10% of the smaller edge.
    """
    if not (
        _scalar(share)
        and _magnitude_bound(share - exact("1/2")) < exact("1/2")
        and all(isinstance(end, tuple) and len(end) == 2 for end in (first, second))
    ):
        return False
    f1, a = first
    f2, b = second
    if not (isinstance(f1, str) and f1 and f1 == f2 and all(map(_length, (a, b, mixed)))):
        return False
    difference = a - b
    # Compare both signs to both edges. The full bound must be inside the cutoff.
    return all(
        (edge / 10 + signed).least > 0 for edge in (a, b) for signed in (difference, -difference)
    )


def _linear_edge(share, a, b):
    """Interpolate between two end-member edges by mole fraction of the second."""
    return a + share * (b - a)


@law(when=_small_mismatch)
def vegard(share, first, second, mixed):
    """A cubic solid solution's edge is approximately the mole-fraction-weighted mean.

    Supply each end member as (form, edge) and the measured edge of the mixed phase of
    that same form. Compare interior mole fractions with end-member mismatch below 10%
    of the smaller edge. The acceptance band is within 0.5% of the mean. These are the
    program's limits for the comparison, not material constants. Ahtee's KBr-KI and
    RbCl-RbBr measurements lie about 0.12% and 0.25% above the line. Barrett and Wallace's
    NaCl-KCl end members differ by about 11.55%, outside this comparison's range.
    """
    average = _linear_edge(share, first[1], second[1])
    return abs(mixed - average) <= average / 200


def _ahtee_edge(text, entry):
    """Read an Ahtee cubic edge from the COD, assuming one last digit of standard uncertainty."""
    return measured(f"{text}(1)e-10 m", "ahtee-1969", sample=f"COD {entry}")


@theorem
def diffraction_shows_small_positive_departures_from_linear_mixing():
    """Ahtee's KBr-KI and RbCl-RbBr measurements are close to the line but lie above it.

    Read a and the reported compositions from COD 9009734, 9009735, 9009742 and
    9009736, 9009737, 9009740 respectively. The records list one Fm-3m phase each.
    They give no measurement temperature or uncertainty. We assume one last digit
    of standard uncertainty on each edge and use the reported fractions.
    """
    form = "Fm-3m"
    for first, second, mixed, share in (
        (
            _ahtee_edge("6.5847", 9009734),
            _ahtee_edge("7.0491", 9009735),
            _ahtee_edge("6.8717", 9009742),
            exact("0.6"),
        ),
        (
            _ahtee_edge("6.5790", 9009736),
            _ahtee_edge("6.8768", 9009737),
            _ahtee_edge("6.7149", 9009740),
            exact("0.4"),
        ),
    ):
        if not vegard(share, (form, first), (form, second), mixed):
            return False
        if not mixed > _linear_edge(share, first, second):
            return False
        if vegard(1 - share, (form, first), (form, second), mixed):
            return False
    return True


@theorem
def a_measured_solid_solution_is_outside_the_size_range():
    """NaCl-KCl exceeds 10% mismatch, although its near-equimolar cell is close to the line.

    Table II, observed column, in Barrett and Wallace (1954) gives 6.2916 Å for KCl,
    5.6400 Å for NaCl, and 5.9913 Å at 0.4999 NaCl prepared by weighing the salts.
    The samples were homogenized at 630 °C and quenched. The diffraction cell
    parameters were corrected to 25 °C using thermal expansion data, with reported
    uncertainty ±0.0005 Å. The mixed edge sits about 0.43% above the interpolation.
    """
    form = "Fm-3m"
    kcl, nacl, mixed = (
        measured(f"{text}(5)e-10 m", "barrett-wallace-1954", temperature=quantity("298.15 K"))
        for text in ("6.2916", "5.6400", "5.9913")
    )
    share = exact("0.4999")
    deviation = mixed / _linear_edge(share, kcl, nacl) - 1
    return (
        (kcl - nacl) / nacl > exact("0.1")
        and exact("0.003") < deviation < exact("0.005")
        and not vegard.applies(share, (form, kcl), (form, nacl), mixed)
    )
