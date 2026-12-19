from totum import certificates
from totum.library import LIBRARY, check_once
from totum.witness import Book


def test_low_energy_nuclear_laws_replay_from_their_named_premises() -> None:
    result = check_once(LIBRARY / "nuclei/fission.totum.py")
    assert not result.problems
    laws = {law.name: law for law in result.laws}
    book = Book()
    names = {"quadrupole_stiffness", "inverse_speed_capture"}
    for name in sorted(names):
        book.add_law(laws[name])
    checked = certificates.check(book.data())
    assert not checked.problems
    standing = dict(checked.laws)
    assert {name: standing[name] for name in names} == dict.fromkeys(names, "derived")
