# Lee change requests from leemath

Each item: the request, a minimal reproducer in `doc/repro/`, the current workaround, and its status.
leemath never edits the lee repository; the Lee core session makes these changes.

## 1. `linarith` (and `nlinarith`, `positivity`, `field_simp`) over any linear ordered field

**Request.** lean-minilib builds all of its analysis (limits, derivatives, series, integrals,
`exp`/`log`/trig, measure, probability: about 170 of its 240 modules) on an *axiomatized* real
type `Real : Type` with an ordered-field structure, and closes about 3,800 goals with core
`grind` used as `linarith` + `ring` over that abstract field. Lee's `ring` already works over
any `Std.CommRing` instance, but `linarith`, `nlinarith`, `positivity` and `field_simp` are
hard-wired to `Rat` (and `Int`/`Nat`).

Wanted: a standard class for ordered fields in `Std` (e.g. `Std.OrderedField F` on top of the
`CommRing` mixin with `LE`/`LT`, `Inv`/`Div`, `≤` a total order compatible with `+` and with `*`
by nonnegatives, `0 < 1`, `a ≠ 0 → a * a⁻¹ = 1`, and `<` ↔ `≤ ∧ ≠` or `¬ ≥`), a `Rat` instance,
and the tactics above working over any carrier with an instance (Fourier–Motzkin certificates
only need ordered-field laws). Numerals: `(2 : F)` (an `OfNat F n` that is `((n : Int) : F)`)
should be understood by `ring`/`linarith`.

**Reproducer.** `doc/repro/r1_generic_linarith.lee` (`ring` passes, `linarith` fails: "the goal
is not … over `Rat`").

**Workaround.** Port the modules that do not need `Real` first (logic, sets, algebra, number
theory, combinatorics). For `Real` itself, order lemmas proved by hand from the class fields.

**Status.** requested 2026-12-25.
