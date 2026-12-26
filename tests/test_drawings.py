"""One molecule can be drawn in several ways, and a mechanism must not care which was used."""

import pytest
from reference_time import within_seconds

from totum import (
    Br,
    C,
    ChemError,
    Cl,
    H,
    Mechanism,
    O,
    Species,
    arrow,
    double,
    ion,
    mechanism,
    read_smiles,
    site,
)
from totum.chemistry.drawings import standard
from totum.chemistry.graphs import Graph

BROMIDE, PROTON = ion(Br, -1), ion(H, 1)


def _ways(text: str) -> int:
    graph = read_smiles(text).graph
    assert isinstance(graph, Graph)
    count = 1
    for part in standard(graph, text):
        count *= len(part.ways)
    return count


def _diene_closes_with_ethylene() -> Mechanism:
    a, b = [site(C) for _ in range(4)], [site(C) for _ in range(2)]
    return mechanism(
        (a[0] - double - a[1] - a[2] - double - a[3], b[0] - double - b[1]),
        arrow(a[0] - a[1], a[1] - a[2]),
        arrow(a[2] - a[3], a[3] - b[0]),
        arrow(b[0] - b[1], b[1] - a[0]),
    )


def _same(found: list[Species], others: list[Species]) -> bool:
    return len(found) == len(others) and all(any(x == y for y in others) for x in found)


def _made(kind: Mechanism, *molecules: Species) -> list[Species]:
    return [s for way in kind(*molecules) for s in way.products.amounts]


@pytest.mark.parametrize(
    ("text", "ways"),
    [
        ("c1ccccc1", 2),
        ("Cc1ccccc1", 2),
        ("c1ccc2ccccc2c1", 3),
        ("c1ccc(cc1)-c1ccccc1", 4),
        ("C=CC=C", 1),
        ("CC(=O)[O-]", 2),
        ("C=C[CH2+]", 2),
        ("C[N+](=O)[O-]", 2),
        ("CC(=O)N", 1),
        ("c1ccsc1", 1),
        ("CS(C)=O", 1),
        ("[O-]c1ccccc1", 5),
        ("C=[N+]=[N-]", 3),
        ("NC(N)=[NH2+]", 4),
        ("CC=[OH+]", 2),
        ("CC(=O)C", 1),
    ],
)
def test_a_molecule_is_drawn_in_every_standard_way(text: str, ways: int) -> None:
    """Counted by hand.

    Phenolate has two with O-, and C- at two ortho places and one para. Diazomethane has the minus
    at N or at C, and a third with six electrons around C+. Such a C+ also gives guanidinium a
    fourth, beside the three with the plus on a nitrogen, and protonated ethanal a second.
    """
    assert _ways(text) == ways


@pytest.mark.parametrize(
    ("one", "other"),
    [
        ("CC1=CC=CC=C1", "CC1C=CC=CC=1"),
        ("CC1=C(C)C=CC=C1", "CC1C(C)=CC=CC=1"),
        ("CC1=C(Cl)C=CC=C1", "CC1=CC=CC=C1Cl"),
    ],
)
def test_two_drawings_of_one_ring_react_alike(one: str, other: str) -> None:
    """They were equal, but a mechanism found its double bonds only where they were drawn."""
    first, second, ethylene = read_smiles(one), read_smiles(other), read_smiles("C=C")
    assert first == second
    closes = _diene_closes_with_ethylene()
    made = _made(closes, first, ethylene)
    assert made
    assert _same(made, _made(closes, second, ethylene))


def test_a_charge_shared_by_two_atoms_is_found_on_both() -> None:
    """The two drawings of this cation are equal, so each must give both bromides."""
    coming, charged = site(Br, charge=-1), site(C, charge=1)
    capture = mechanism((coming, charged), arrow(coming, coming - charged))
    both = [read_smiles("CC(Br)C=C"), read_smiles("CC=CCBr")]
    for text in ("C[CH+]C=C", "CC=C[CH2+]"):
        assert _same(_made(capture, BROMIDE, read_smiles(text)), both)


def test_a_proton_joins_either_oxygen_of_a_carboxylate_once() -> None:
    proton, oxygen = site(H, charge=1), site(O, charge=-1)
    join = mechanism((proton, oxygen), arrow(oxygen, oxygen - proton))
    assert _made(join, PROTON, read_smiles("CC(=O)[O-]")) == [read_smiles("CC(=O)O")]


def test_a_drawing_with_more_charges_than_needed_is_refused() -> None:
    coming, carbon = site(H, charge=1), site(C, charge=-1)
    join = mechanism((coming, carbon), arrow(carbon, carbon - coming))
    with pytest.raises(ChemError, match=r"draw C2H4 with fewer charges, such as C=C$"):
        join(PROTON, read_smiles("[CH2+][CH2-]"))


def test_the_drawings_of_large_molecules_are_found_quickly() -> None:
    """Rings apart from each other are taken apart, so ten of them are not 1024 drawings."""
    with within_seconds(10):
        assert _ways("C(c1ccccc1)" * 10) == 2**10
        assert _ways("Cc1c([N+](=O)[O-])cc([N+](=O)[O-])cc1[N+](=O)[O-]") == 16
        proton, near, far = site(H, charge=1), site(C, hydrogens=1), site(C, hydrogens=1)
        add = mechanism((proton, near - double - far), arrow(near - far, near - proton))
        assert add(PROTON, read_smiles("C" + "C(c1ccccc1)" * 6))


def test_a_refused_drawing_comes_with_one_to_use() -> None:
    proton, carbon = site(H, charge=1), site(C)
    join = mechanism((proton, carbon), arrow(carbon, carbon - proton))
    with pytest.raises(ChemError, match=r"fewer charges, such as CS\(C\)=O$"):
        join(PROTON, read_smiles("C[S+](C)[O-]"))
    with pytest.raises(ChemError, match=r"such as CCS\(C\)=C, with the hands and sides"):
        join(PROTON, read_smiles("CC[S@+](C)[CH2-]"))


def test_a_mechanism_takes_the_cation_that_another_one_made() -> None:
    """It has six electrons around C+, and is equal to one with C=O+, so both must react alike."""
    carbon, leaving = site(C), site(Cl)
    leave = mechanism(carbon - leaving, arrow(carbon - leaving, leaving))
    cations = [s for s in _made(leave, read_smiles("COCCl")) if s.charge == 1]
    assert cations == [read_smiles("C[O+]=C")]
    coming, charged = site(Br, charge=-1), site(C, charge=1)
    capture = mechanism((coming, charged), arrow(coming, coming - charged))
    for cation in (*cations, read_smiles("C[O+]=C")):
        assert _made(capture, BROMIDE, cation) == [read_smiles("COCBr")]


@pytest.mark.parametrize(
    ("text", "better"),
    [
        ("C/C=C/[CH-]C", "CC=C[CH-]C"),
        ("C/C=C\\[CH-]C", "CC=C[CH-]C"),
        ("C[CH-]/C=C/C", "CC=C[CH-]C"),
        ("C[CH-]/C=C\\C", "CC=C[CH-]C"),
        ("C/C=C(/C/C=C/C)[CH-]C", "CC=C(C/C=C/C)[CH-]C"),
        ("F[C@H](Cl)/C=C/[CH-][C@@H](F)Cl", "F[C@H](Cl)C=C[CH-][C@@H](F)Cl"),
    ],
)
def test_a_side_that_the_other_drawing_cannot_state_is_refused(text: str, better: str) -> None:
    """One end gives E-pent-2-ene. The other gives pent-2-ene, and nothing says which.

    The error shows what to draw instead. Only the marks that cause this are gone from it.
    """
    proton, carbon = site(H, charge=1), site(C, charge=-1)
    join = mechanism((proton, carbon), arrow(carbon, carbon - proton))
    with pytest.raises(ChemError, match="side of a double bond") as refused:
        join(PROTON, read_smiles(text))
    shown = read_smiles(str(refused.value).rsplit("draw ", 1)[1].split()[0])
    assert shown == read_smiles(better)
    assert join(PROTON, shown)


def test_a_side_is_kept_where_the_double_bond_stays() -> None:
    """The ends of this ion differ, so its two products do too, and each says what is known."""
    proton, carbon = site(H, charge=1), site(C, charge=-1)
    join = mechanism((proton, carbon), arrow(carbon, carbon - proton))
    made = _made(join, PROTON, read_smiles("C/C=C/[CH-]CC"))
    assert _same(made, [read_smiles("C/C=C/CCC"), read_smiles("CCC=CCC")])


def test_a_hand_beside_a_charge_that_moves_is_kept() -> None:
    """The minus of this ion is on either oxygen. Its sulfur keeps four things around it."""
    proton, oxygen = site(H, charge=1), site(O, charge=-1)
    join = mechanism((proton, oxygen), arrow(oxygen, oxygen - proton))
    drawings = ["C[S@](=O)[18O-]", "C[S@]([O-])=[18O]"]
    expected = [read_smiles("C[S@](=O)[18OH]"), read_smiles("C[S@](O)=[18O]")]
    for text in drawings:
        assert _same(_made(join, PROTON, read_smiles(text)), expected)
    carbon_hand = "F[C@H](Cl)C=C[CH2-]"
    grab = site(C, charge=-1)
    take = mechanism((proton, grab), arrow(grab, grab - proton))
    made = _made(take, PROTON, read_smiles(carbon_hand))
    assert _same(made, [read_smiles("F[C@H](Cl)C=CC"), read_smiles("F[C@H](Cl)CC=C")])


def test_a_sheet_with_too_many_drawings_is_refused_only_where_a_site_lands() -> None:
    """Thirteen benzene rings in a row have two ways each, which is over 8000.

    The CH2 has room for site 2, so it is site 3 that lands on the rings.
    """
    sheet = _ladder(13)
    leaving, carbon, coming = site(Br), site(C, joined=4), site(O, charge=-1)
    swap = mechanism(
        (coming, carbon - leaving),
        arrow(coming, coming - carbon),
        arrow(carbon - leaving, leaving),
    )
    assert len(swap(read_smiles("[OH-]"), read_smiles(sheet))) == 1
    proton, any_carbon = site(H, charge=1), site(C)
    far = site(C)
    add = mechanism((proton, any_carbon - double - far), arrow(any_carbon - far, far - proton))
    with pytest.raises(ChemError, match=r"over 4000 ways.*site 3, C"):
        add(PROTON, read_smiles(sheet))


def _ladder(rings: int) -> str:
    """Benzene rings joined in a row by single bonds, with a CH2Br at the end."""
    return "BrC" + "c1ccc(cc1)" * rings + "[H]"
