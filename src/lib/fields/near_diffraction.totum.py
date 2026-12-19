"""Scalar diffraction of a plane wave traveling along positive z.

The grid sums spherical wavelets with the Kirchhoff obliquity factor. The closed forms
use the paraxial Fresnel model. Polarization, wavelength-size openings, evanescent fields
and multiple scattering require a different model.
"""

_optics = use("optics")
use("sources")
_metre = quantity("1 m")


def _length(value, name, positive=False):
    if not isinstance(value, Quantity) or value.dimension != _metre.dimension:
        raise ChemError(f"{name} must be a length quantity with a unit")
    if positive and value.least <= 0:
        raise ChemError(f"{name} must be strictly positive throughout its bounds")
    return value


def _point(values):
    if not isinstance(values, (tuple, list)) or len(values) != 3:
        raise ChemError("write a point or side as three length quantities")
    return vector([_length(value, "coordinate") for value in values])


def _cell(patch, screen, wave_number, wavelength, full):
    if not isinstance(patch, (tuple, list)) or len(patch) != 3:
        raise ChemError("write a cell as (centre, first full side, second full side)")
    centre, u, v = map(_point, patch)
    normal = cross(u, v)
    area = sqrt(dot(normal, normal))
    if area.least <= 0 or normal[2].least < 0:
        raise ChemError("a cell needs positive area and a normal toward positive z")
    d = screen - centre
    # This lower bound uses only the vertical gap and works even over very wide cells.
    gap = d[2] - (abs(u[2]) + abs(v[2])) / 2
    if gap.least <= 0:
        raise ChemError("the screen must lie strictly above the entire cell")
    if not full:
        return amplitude(0), area / (wavelength * gap)

    r = sqrt(dot(d, d))
    n = normal / area
    obliquity = (n[2] + dot(n, d) / r) / 2
    # Remove the common incident phase at the screen, and include 1/i.
    field = (
        phase(wave_number * (r - d[2])) * amplitude(0, -1) * (area * obliquity / (wavelength * r))
    )
    error = 0 * (area / (wavelength * gap))
    transverse = [abs(d[i]) + (abs(u[i]) + abs(v[i])) / 2 for i in (0, 1)]
    excess = sum(component**2 for component in transverse) / (2 * gap)
    for side in (u, v):
        length = sqrt(dot(side, side))
        # The path derivative along a unit tangent e is e_z - d·e/R.
        # Combine the vertical terms before bounding: R-d_z = (d_x²+d_y²)/(R+d_z).
        # The vertical gap bounds R and half the denominator from below everywhere.
        projection = sum(transverse[i] * abs(side[i]) for i in (0, 1))
        rate = wave_number * (abs(side[2]) * excess + projection) / (length * gap)
        # For K = (n_z/R + n·d/R²)/2, |K| <= 1/gap,
        # |K'| <= 2/gap² and |K''| <= 9/gap³ by the product rule.
        curvature = 9 / gap**3 + 4 * rate / gap**2 + (rate**2 + wave_number / gap) / gap
        error += length**2 * curvature * area / (24 * wavelength)
    return field, error


def wavelet_amplitude(wavelength, screen, cells, boundary=()):
    """Enclose the scalar field relative to the incident plane wave at the screen.

    A cell is (centre, first full side, second full side), each a triple of lengths.
    The sides span a parallelogram about its centre and their cross product sets its normal.
    Cells may lie in different planes. Supply disjoint interiors, including every wholly open
    cell in `cells` and every possibly partly open cell in `boundary`. The result holds for
    any open subset of the boundary cells. There is no contribution outside these two lists.

    Tensor midpoint quadrature adds each side's squared length times a bound on the
    corresponding second derivative, divided by 24. A boundary cell contributes at most
    its area divided by wavelength and minimum distance, since the obliquity is at most one.
    The radii bound integration of the scalar kernel for the supplied geometry.
    """
    _length(wavelength, "wavelength", positive=True)
    screen = _point(screen)
    wave_number = 2 * pi / wavelength
    field, error = amplitude(0), amplitude(0).re
    for group, full in ((cells, True), (boundary, False)):
        if not isinstance(group, (list, tuple)):
            raise ChemError("supply the cells and boundary as lists or tuples of cells")
        for patch in group:
            sample, missed = _cell(patch, screen, wave_number, wavelength, full)
            field += sample
            error += missed
    width = Quantity.bounded(exact(0), error.dimension, error.most) + 0 * error
    return amplitude(field.re + width, field.im + width)


def _edge_range(offset, distance, wavelength, *_case):
    """The screen is over 100 wavelengths away, absolute offset ≤ distance/10,
    and offset⁴ ≤ wavelength times distance³/100.
    """
    _length(offset, "offset")
    _length(distance, "screen distance", positive=True)
    _length(wavelength, "wavelength", positive=True)
    return (
        (distance - 100 * wavelength).least > 0
        and (distance - 10 * abs(offset)).least >= 0
        and (wavelength * distance**3 / 100 - offset**4).least >= 0
    )


def _circle_range(radius, distance, wavelength, *_case):
    """The diameter and screen distance exceed 100 wavelengths, radius ≤ distance/10,
    and radius⁴ ≤ wavelength times distance³/100.
    """
    _length(radius, "radius", positive=True)
    return _edge_range(radius, distance, wavelength) and (2 * radius - 100 * wavelength).least > 0


def _require(rule, *case):
    if not rule.applies(*case):
        raise ChemError(f"{rule.name} does not cover this case; it holds when: {rule.when.__doc__}")


def _edge(offset, distance, wavelength):
    c, s = fresnel(offset * sqrt(2 / (wavelength * distance)))
    return ((1 / 2 + c) ** 2 + (1 / 2 + s) ** 2) / 2


def _circle(radius, distance, wavelength):
    number = radius**2 / (wavelength * distance)
    return 2 - 2 * cos(pi * number)


@law(when=_edge_range)
def straight_edge(offset, distance, wavelength, relative_intensity):
    """A half-plane gives the squared Cornu amplitude, with positive offset into the light.

    The edge is straight and unbounded. The paraxial law requires a screen over 100
    wavelengths away, |offset| <= distance/10, and offset^4 <= wavelength*distance^3/100.
    It gives 1/4 of the unobstructed intensity on the geometric edge.
    """
    return agrees(_edge(offset, distance, wavelength), relative_intensity)


@law(when=_circle_range)
def circular_opening(radius, distance, wavelength, relative_intensity):
    """On axis a round opening gives 2 - 2 cos(pi N), with N = radius²/(wavelength*distance).

    The diameter and screen distance exceed 100 wavelengths. The paraxial law requires
    radius <= distance/10 and radius^4 <= wavelength*distance^3/100.
    """
    return agrees(_circle(radius, distance, wavelength), relative_intensity)


@law(when=_circle_range)
def arago_spot(radius, distance, wavelength, relative_intensity):
    """On axis behind a round opaque disk the paraxial intensity is the unobstructed intensity.

    The diameter and screen distance exceed 100 wavelengths. The paraxial law requires
    radius <= distance/10 and radius^4 <= wavelength*distance^3/100.
    """
    return agrees(exact(1), relative_intensity)


def edge_intensity(offset, distance, wavelength):
    """Calculate the straight-edge law in its range."""
    _require(straight_edge, offset, distance, wavelength)
    return _edge(offset, distance, wavelength)


def circular_intensity(radius, distance, wavelength):
    """Calculate the circular-opening law in its range."""
    _require(circular_opening, radius, distance, wavelength)
    return _circle(radius, distance, wavelength)


def arago_intensity(radius, distance, wavelength):
    """Calculate the Arago-spot law in its range."""
    _require(arago_spot, radius, distance, wavelength)
    return 1 + 0 * (radius / distance + wavelength / distance)


@theorem
def the_radial_fresnel_integral_and_its_complement():
    """Substitute squared radius for radius in the planar Fresnel integral.

    If p = pi*r²/(wavelength*distance), the normalized radial field has differential
    (sin(p) - i*cos(p)) dp. The primitive is -cos(p) - i*sin(p). At the origin
    it is -1, so the open disk field is 1 - exp(i*p). Subtract it from the
    unit incident field to obtain the complementary opaque disk field exp(i*p).
    """
    p, rim = angle("phase"), angle("rim phase")
    c, s = cos(p), sin(p)
    with given(rim > 0):
        real = integral(-c, [(p, 1)], by=p, start=0, end=rim)
        imag = integral(-s, [(p, 1)], by=p, start=0, end=rim)
        return (
            show(partial(-c, p) == s)
            and show(partial(-s, p) == -c)
            and show(real == 1 - cos(rim))
            and show(imag == -sin(rim))
            and show(real**2 + imag**2 == 2 - 2 * cos(rim))
            and show((1 - real) ** 2 + imag**2 == 1)
        )


@theorem
def the_half_plane_intensity_from_its_fresnel_integrals():
    """Scale both transverse coordinates by sqrt(2/(wavelength*distance)).

    The kernel separates. Across the infinite direction the integral is 1+i.
    Across the edge it is (1/2+C) + i*(1/2+S), by evenness and the values at
    infinity. The propagation prefactor is 1/(2i) after this change of
    variables. The algebra below proves the resulting intensity for any C
    and S. Replaying the improper oscillatory integrals awaits a Fresnel
    tail rule in the symbolic prover. The numerical integrals have bounds.
    """
    x, y = unknown("half plus C"), unknown("half plus S")
    return show(((x + y) / 2) ** 2 + ((y - x) / 2) ** 2 == (x * x + y * y) / 2)


def _far_slit(width, offset, distance, wavelength):
    """The slit exceeds 100 wavelengths, its Fresnel number is at most 1/10000,
    and absolute offset times width is at most wavelength times distance.
    """
    _length(width, "slit width", positive=True)
    _length(offset, "offset")
    _length(distance, "screen distance", positive=True)
    _length(wavelength, "wavelength", positive=True)
    return (
        (width - 100 * wavelength).least > 0
        and (wavelength * distance / 10000 - width**2).least >= 0
        and (wavelength * distance - abs(offset) * width).least >= 0
    )


def _slit_grid(width, offset, distance, wavelength):
    """Sum spherical wavelets over 100 strips of a rectangle one tenth as high as it is wide."""
    height, step, zero = width / 10, width / 100, 0 * _metre
    cells = [
        (((i + 1 / 2) * step - width / 2, zero, zero), (step, zero, zero), (zero, height, zero))
        for i in range(100)
    ]
    field = wavelet_amplitude(wavelength, (offset, zero, distance), cells)
    # Scale out the area and centre-to-screen spherical spreading at this angle.
    return (field * (wavelength * sqrt(distance**2 + offset**2) / (width * height))).probability


_wave = quantity("500 nm")
_width = quantity("100 um")
_far = quantity("1 km")
_zero = 0 * _metre
_off_axis = _far * _wave / (2 * _width)


@reduction(
    of=_slit_grid,
    when=_far_slit,
    tried=[(_width, _zero, _far, _wave), (_width, _off_axis, _far, _wave)],
    within=exact("0.001"),
)
def far_slit_intensity(width, offset, distance, wavelength):
    """In the far field the linear phase across the slit gives the squared sinc pattern.

    The observable is intensity after scaling out the area and spherical spreading,
    on the same screen as the raw grid. Linearizing distance across the rectangle
    drops at most pi*(width²+height²)/(4*wavelength*distance) radians, by the bound
    1/distance on the distance Hessian. The obliquity and residual spreading tend to
    one near the axis. The grid retains both of them and the exact spherical phase.
    """
    return _optics.one_slit_brightness(width, atan(offset / distance), wavelength)


@theorem
def each_law_refuses_to_leave_its_range():
    """At the edge intensity is 1/4, at Fresnel number one the round opening gives four."""
    radius, distance = quantity("1 mm"), quantity("2 m")
    assert straight_edge(_zero, distance, _wave, 1 / 4)
    assert circular_opening(radius, distance, _wave, 4)
    assert arago_spot(radius, distance, _wave, 1)
    assert not straight_edge.applies(_zero, _wave, _wave, 1 / 4)
    assert not circular_opening.applies(_wave, distance, _wave, 4)
    assert not arago_spot.applies(_wave, distance, _wave, 1)
    assert far_slit_intensity.applies(_width, _zero, _far, _wave)
    return not far_slit_intensity.applies(_width, _zero, _wave, _wave)


def _edge_slope(u):
    """Differentiate the normalized half-plane intensity with respect to Fresnel coordinate."""
    c, s = fresnel(u)
    phase_angle = pi * u**2 / 2
    return (1 / 2 + c) * cos(phase_angle) + (1 / 2 + s) * sin(phase_angle)


@theorem
def fresnels_third_dark_fringe_lies_within_his_reading_error():
    """Crew pp. 85 and 130, observation 20, third dark band, 5.83 mm from the shadow.

    Fresnel reports repeat readings varying by at most 0.03 to 0.04 mm on the large
    fringes. Use 0.04 mm as the reading radius for the 3.995 m configuration. The wavelength
    was inferred from a separate interference experiment, rather than fitted to this fringe.

    Completing the square in the sum of the source and screen quadratic phases gives
    effective distance ab/(a+b) and transverse magnification (a+b)/a. In screen
    coordinates the scale is therefore sqrt(wavelength*b*(a+b)/(2*a)).
    """
    key = "fresnel-crew-1900"
    # For the setup inputs the last reported digit supplies a rounding allowance.
    a = measured("3.018(1) m", key)
    b = measured("3.995(1) m", key)
    wavelength = measured("638(1) nm", key)
    observed = measured("5.83(4) mm", key)
    scale = sqrt(wavelength * b * (a + b) / (2 * a))
    # Bracket the third minimum by the derivative signs, independently of the reading.
    # In this bracket sin phase is negative, cos phase is positive, and both shifted
    # Fresnel integrals are positive. Consequently the second derivative is positive.
    lo, hi = exact("3.390"), exact("3.393")
    assert 11 < lo**2 < hi**2 < 12
    c, s = fresnel(Quantity.bounded((lo + hi) / 2, amplitude(0).re.dimension, (hi - lo) / 2))
    assert c > -1 / 2 and s > -1 / 2
    assert _edge_slope(lo) < 0 < _edge_slope(hi)
    return observed.least < (lo * scale).least and (hi * scale).most < observed.most
