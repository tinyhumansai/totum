"""The possible rotation orders of a two- or three-dimensional periodic lattice.

See International Tables for Crystallography, Vol. A, §8.1.5 (crystallographic symmetry
operations). The trace in a lattice basis is an integer. In an orthonormal basis it is
twice the cosine of the rotation angle, plus one in three dimensions for the fixed axis.
"""

from totum import crystallographic_restriction as _checked_rotation


def _lattice_rotation(transform, metric, order):
    """The integer transform has determinant one and preserves a matching 2D or 3D positive definite
    rational Gram matrix. The proposed order is a positive integer.
    """
    if type(order) is not int or order < 1:
        return False
    try:
        _checked_rotation(transform, metric)
    except ChemError:
        return False
    return True


@law(when=_lattice_rotation)
def crystallographic_restriction(transform, metric, order):
    """The rotation returns every point to itself first after the proposed number of applications.

    The exact certificate limits the order to 1, 2, 3, 4, or 6.
    """
    return _checked_rotation(transform, metric).order == order


@theorem
def a_quarter_turn_of_the_square_lattice_has_order_four():
    """A quarter turn of square coordinates has order four."""
    return crystallographic_restriction(((0, -1), (1, 0)), ((1, 0), (0, 1)), 4)


@theorem
def cycling_the_cube_axes_has_order_three():
    """Cycling the three coordinates of a cube rotates around its body diagonal."""
    cycle = ((0, 0, 1), (1, 0, 0), (0, 1, 0))
    metric = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    return crystallographic_restriction(cycle, metric, 3) and not crystallographic_restriction(
        cycle, metric, 5
    )


@theorem
def a_shear_falls_outside_the_law():
    """The square lattice shear preserves the lattice and changes lengths."""
    return not crystallographic_restriction.applies(((1, 1), (0, 1)), ((1, 0), (0, 1)), 1)
