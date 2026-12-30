# Architecture decision records

Each decision has a numbered page. Numbers 0037, 0045, and 0048 were never assigned. ADR 23
and ADR 24 were each assigned twice in the original history. Their later records are numbered
0077 and 0078. The duplicate number 0075 was resolved by numbering the root rule 0080. Earlier links to ADR 23 or ADR 24 are linked to the intended record by filename.
Number 0100 was assigned three times on one day. The OpenQASM export keeps it. The records on complex
Gamma integrals and on words that name every premise are numbered 0103 and 0104.

[ADR 81](0081-state-core-laws-and-check-what-follows.md) records how library laws get
a standing and how derivations are checked.

[ADR 87](0087-causal-structure.md) sets the scope of causal claims along light rays and in
spherical symmetry.

[ADR 92](0092-indexed-folds-use-induction.md) records how indexed folds use ordinary induction.

[ADR 102](0102-derive-laws-from-checked-theorems.md) lets named laws build on checked
theorems and keeps the arguments of analytic atoms in their certificates.

[ADR 105](0105-fields-of-unknown-shape-and-first-order-parts.md) records fields of unknown shape and proposes replayable first-order parts.

[ADR 106](0106-hand-a-motion-over-by-one-claim.md) records `handed_over`, which puts two motions with different rates together by checking that each claim the second starts from follows from one claim of the first.

[ADR 108](0108-whole-numbers-in-motions.md) lets a whole number be a fixed number of a motion, and has the prover take `k - 1 >= 0` from `k > 0` for a whole k.

[ADR 109](0109-moments-by-a-deadline-and-the-first-one.md) records `joined` with `by`, whose moment comes by a deadline, and with `first`, whose moment is the first at which something is so.

[ADR 110](0110-numbers-the-same-for-all.md) records `same_for_all`: numbers, each made of its own list alone, whose formulas are in the proof file and not in the words.

[ADR 111](0111-what-a-motion-does-for-the-rest-of-its-life.md) records `goes`, which says that each motion goes one of some ways for the rest of its life, with assumptions about its whole life and splits, and no method.

[ADR 112](0112-fields-in-motions.md) lets a field of unknown shape be in the rates and claims of six motion rules, with a jet that stands only for itself where a statement is put in.

[ADR 113](0113-what-holds-at-every-point.md) records `everywhere`, a premise about fields at every point, with an example that meets it and a step that uses it at a point.

[ADR 114](0114-differentiate-an-identity-on-an-open-set.md) records the step `differentiated`, which differentiates an identity of a premise that holds on an open set.

[ADR 116](0116-derivatives-in-the-start.md) records `tangent`, derivatives of a motion's state at a time in its start, which `joined` says and the second checker differentiates again.

[ADR 119](0119-numbers-a-motion-defines.md) records `follow`, numbers that a motion defines, such as how long a ball is in the air as a function of its throw, with the step `ends` that gives them a value and their derivatives in the arguments, with the moment moving.

[ADR 120](0120-numbers-a-motion-defines-in-rates.md) lets such a number be in the rates of `lasts`, `happens`, `hits`, `eventually` and `joined`, with facts at each moment from `ends` there.

[ADR 117](0117-clocks-that-restart-at-events.md) records events that have to happen, with `first`, so that a clock they start again is the time since the last one, and `so` with `when`, said only at some moments.

[ADR 118](0118-either-side-of-a-question.md) adds `whether`, a question about numbers that prints the same words whichever side is shown, with the side in a last line.

[ADR 121](0121-fields-known-to-exist.md) lets `same_for_all` choose a field, with a polynomial witness in the proof file, and `claimed_everywhere` say what is claimed of it at every point.

[ADR 122](0122-premises-around-numbers-and-in-goes.md) lets premises at every point stand around `same_for_all` with numbers alone, checked in the statement inside, and lets `goes` take fields and premises, with each side of a split taking only premises that are here.

[ADR 123](0123-whole-numbers-in-premises.md) lets a premise at every point hold whole numbers and whole powers of fixed numbers, as `p ** (2 * N)`, with a proof that it has a value where it holds, and a chosen field be made of whole numbers, with whole powers of exact numbers in its witness.

[ADR 124](0124-names-in-the-printed-words.md) adds `let`, a name for a formula that only the printed words use, with a line `name stands for ...` first, and refuses a name over what the words bind after its line.

[ADR 125](0125-higher-derivatives-in-the-start.md) gives `tangent` derivatives of any order in the start, along several directions and in numbers that are moved, and prints one line for their rates.

[ADR 126](0126-numbers-a-motion-defines-in-claims.md) lets a number that a motion defines be in what a motion says, differentiated along it by the chain rule, and in `goes`, `tells` and `same_for_all`, with starts and times that have roots.

[ADR 127](0127-caps-as-a-proof-file-is-read.md) caps what a proof file may hold as it is read, with one reader of every number, powers of at most 1,000, names of at most 1,000 characters and statements nested at most 200 levels deep, and has the prover refuse first what the caps refuse.

[ADR 128](0128-a-cap-on-the-exact-numbers-of-a-check.md) refuses a number of more than 131,072 bits in its top or bottom wherever a check works one out exactly, and asks a power by its size before it is made.

[ADR 129](0129-bounded-work-for-every-check.md) gives each statement and each law a budget of work sized by its bytes, which the arithmetic of the checker spends before it works, holds what a statement keeps and makes, lets a caller cap the whole file, and has the prover refuse first what the checker would refuse for work or size.

[ADR 130](0130-moments-one-after-another.md) says moments one after another in `joined` and in the parts of endings and ways: the first moment after the start (`after`), later moments (`then`), that one comes (`comes`), what is so up to it (`up_to`), and what is so from the last one on, each stretch checked in turn.

[ADR 131](0131-claims-at-the-moments-at-which-something-is-so.md) lets a part of an ending or a way say what is so at the moments at which something is, with `so` and `when` as `lasts` has them, shown from `when` and from what holds from the moment reached on, and refused in an answer from later.

[ADR 132](0132-questions-about-how-a-motion-goes.md) lets `whether` ask how each motion from a set of starts goes, in words that are the same whichever side is shown: yes by a `goes` that says all that is asked, and no by an exact point, a `goes` from it whose way the checker forms as the other side, and a `lasts_for` that says how long the motion goes on, or for ever.

[ADR 133](0133-a-moment-that-is-assumed-to-come.md) lets `goes` assume with `sure=True` that a moment comes, so that a motion that ends first is not spoken of, and gives a proof nothing more by it.

[ADR 134](0134-definitions-whose-rates-divide.md) lets the rates of a motion that defines numbers divide by its unknowns, has `follow` ask the second checker's own rule for a definition, and lets `lasts_for` use the polynomials that last to show that no divisor is zero.

[ADR 135](0135-bounds-on-the-exact-pi.md) lets a proof use a rational bound below and above the exact pi, which the checker works out itself, and has the prover use them only in a second run of a claim that is not shown without them.

[ADR 136](0136-names-inside-a-definition.md) prints a name of one motion's own unknowns and arguments inside that motion's block, after the line that binds them, and refuses a name of a motion and of what is outside it, or of the argument in which the motion is differentiated.

[ADR 137](0137-numbers-a-motion-defines-in-the-rates-of-goes.md) lets a number that a motion defines be in the rates of `goes`, by its value at polynomials in plain unknowns, moving or fixed, as averaged motions need, and has a question about a motion take none in its rates.

[ADR 138](0138-fields-in-the-rates-of-derivatives-in-the-start.md) lets the rates of a motion with derivatives in the start hold fields, each of one order more than its derivatives in the rates of the derivatives where the start moves its arguments (at least j + K at a clock it does not move), and holds a field with all else when a number is moved.

[ADR 139](0139-a-chosen-field-said-to-be-a-polynomial.md) lets `same_for_all` say that a field it chooses is a polynomial with fractions for its coefficients, with `polynomial=[...]`, and then takes only such a witness for it.

[ADR 140](0140-several-claims-under-one-choice.md) lets the `show` of `same_for_all` give a list of claims, so that one choice of numbers and fields serves each of them, checks each as one claim and asks that all give one formula, one witness and one list of what is given of the lists.

[ADR 141](0141-motions-with-a-past.md) lets `goes` say what each motion was before its start, as parts of the motion with each rate times minus one, so a limit as t goes to minus infinity can be stated; splits and the side yes of a question compare it, each list of assumptions apart, and no proof reads it yet.

[ADR 142](0142-events-that-choose.md) lets the step of an unknown at an event choose, by guards, among formulas, each case shown with its own proofs, and makes each event of a statement a `Jump` with the whole steps of each case.

[ADR 143](0143-one-event-in-goes.md) lets `goes` have one event that has to happen, whose ways are shown by a `lasts` with that event at the start, by links that carry nothing that the event steps, and by assumptions that name nothing that it steps.

[ADR 144](0144-questions-with-events.md) lets a question about a motion have an event, answered no with a `lasts_for` that has the event and a counter that its box bounds, and has every reader of a `lasts_for` with an event refuse it but the question.

[ADR 145](0145-definitions-whose-rates-hold-another-definitions-numbers.md) lets a definition's rates and `until` hold numbers of an earlier definition by their value at plain unknowns, each C^1 where it has a value, and refuses a step at an outer's own unknowns and a question with such a definition.

[ADR 146](0146-fields-inside-a-definition.md) lets a field of the statement be in a definition's rates, `until` and start, each derivative of one order less than the field, never a field that `same_for_all` chooses, and keeps every fact free of a value of the field. Where a statement with such a definition is used, the field stands only for itself.

[ADR 147](0147-a-bound-on-every-partial-at-once.md) lets one claim bound every partial derivative of order a to b at once, as an atom held only in `B - P >= 0`, read only as the finite conjunction it is, and teaches every walk over atoms to refuse a kind it does not know.

[ADR 148](0148-the-least-or-greatest-over-a-window.md) lets a definition that ends at `at_time` name the least or greatest of a formula over its window as a number, only in what `show` claims, given a value and facts by the steps `over` and `inside`, and refused by name by every reader that differentiates a number.

[ADR 149](0149-derivatives-of-any-order-of-numbers-a-motion-defines.md) lets a motion that defines numbers have an order up to 12, and a claim speak of the derivatives of its numbers through it, as counts in `by`, which no step gives a value yet, and refuses an order above 1 to a motion that holds a field or another's numbers.

[ADR 150](0150-premises-around-a-claim-about-numbers.md) lets a premise at every point stand around a claim about numbers that `show` makes, with its steady numbers worked out from the statement in place of `fixed`, a stated one checked at an instance worked out from the examples, and no other statement using it yet.

[ADR 151](0151-orders-of-definitions-that-hold-fields-or-others-numbers.md) lets a motion of order K hold a field's derivative F^(i) with |i| + K at most its order and another's numbers of order K or more, says its tangents' numbers are one order short, and bounds them so.

[ADR 152](0152-examples-that-name-a-fields-value.md) lets an example name a field's value or jet wherever it names a case, held to the example of the field's premise at every point, lets a stated `show` hold a field's jets in its claim, and asks no checked instance of a stated claim of a defined number that no `meets` can serve.

[ADR 153](0153-the-prover-writes-higher-orders-of-defined-numbers.md) lets the prover write a stated claim of a derivative of order 2 or more of a number that a motion defines, also in a bound, with no checked instance, as no `meets` can serve one, and asks of a bound's template what the checker asks. Its part 2, proposed, reverses half of a decision of ADR 150: under premises the example still meets what is given, and the goals that no `meets` can serve are not worked out there.

[ADR 154](0154-the-least-of-several-formulas.md) writes the least of several formulas over a window as the leasts of groups of one or two, with the less of them in the claim: the prover reads f - P of `over_window` as written, shows a goal written as a square by that square, and puts an example into a root of a square with nothing asked.

[ADR 155](0155-derivatives-in-the-start-said.md), proposed, lets a stated `goes` or `tells` say derivatives in the start of any order with `tangent(..., said=True)`, with no rate or start of a block written or worked out, and lets an open statement say a first derivative of a number that a motion defines with no tangents; no step compares or cites either as shown.

[ADR 156](0156-numbers-a-motion-defines-in-what-is-claimed.md), proposed, lets what a stated `same_for_all` claims of a chosen field hold a number that a motion defines at the field's value, said and not shown, with its value claimed in the words, and lets the prover state a claim of such a number at an argument that holds a field with no checked instance.

[ADR 157](0157-a-field-chosen-after-fields.md), proposed, lets the list of a field that a stated `same_for_all` chooses hold fields of the statement, said and not shown: their lines and what they are taken to be print before the line of what is chosen, whose example and value rest on what is given of the lists alone.

[ADR 159](0159-a-bound-claimed-of-a-chosen-field.md) lets `claimed_everywhere` claim a bound on partial derivatives of a chosen field: stated it is said, and shown it is shown from the witness, by each partial of it in the range at every point of `where`, from what is given of the lists alone.

[ADR 160](0160-fields-of-every-order.md) lets a field be of every order, `order=None`, a smooth field, printed "through every order": every rule asks a field's order only as "at least so much", by one helper, and the index of each jet stays at most 32. A bound of every order (its part A2) is not done yet.

[ADR 162](0162-where-of-what-is-claimed-names-nothing-chosen.md) asks that the `where` of what is claimed at every point name no chosen number or field, only its points and what the lists hold, as a choice could else leave it no point and the claim say nothing.
