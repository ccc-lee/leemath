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

**Status.** fixed in lee 1.4.16 via `Std.OrderedField` (`LinOrdRing`); leemath bridges to it in `OrderBridge`. `r1` itself still fails by design: it states a generic field without the class.

## 2. `ring`: internal error on `0`/`1` of a `CommRing` given by `Zero`/`One`

**Request.** In a `CommRing R` whose `0` and `1` come from `Zero R`/`One R` (as in every
algebraic class of leemath: `Leemath.CommRing` extends `Zero`, `One`, …, and is bridged to
`Std.CommRing` by `CommRing.toStd`), `ring` fails with "internal: the tactic's term does not fit
its goal" on `a * 1 + 0 = a`: it reads the numerals as `((0 : Int) : R)`, `((1 : Int) : R)`,
which are equal to them only propositionally. Wanted: `ring` either treats them as atoms or,
better, takes the equations `((0 : Int) : R) = 0` and `((1 : Int) : R) = 1` (and for `OfNat R n`
in general) from the class (e.g. optional fields or a `CommRing.ofNat_eq` lemma found by name).

**Reproducer.** `doc/repro/r2_ring_zero_one.lee`.

**Workaround.** `rw [← CommRing.intCast_one, ← CommRing.intCast_zero]` before `ring`.

**Status.** fixed in lee 1.4.17 (`ring` rewrites `0`/`1` with `intCast_zero`/`intCast_one` in scope; reproducer passes).

## 3. Core library gaps: `Fin`, `Function.Injective`, `Dvd`/`∣`, `List.Perm`, common `Nat` names

**Request.** Lean-core names that lean-minilib uses everywhere are missing in Lee:
`Fin n`; `Function.Injective`/`Surjective`/`LeftInverse`/`RightInverse`; a `Dvd` class with
`a ∣ b` notation and `Int` divisibility (Std.Gcd has `Nat.dvd` as a plain def, no notation);
`Nat.strongRecOn`-style strong induction; `List.Perm` (with `perm_cons_erase`, `Perm.trans`, …),
`List.Nodup`, `List.range`/`filter` membership lemmas; `Nat.sub_zero`, `Nat.pow_succ`,
`Nat.pow_zero`, `Nat.le_total`, `Nat.lt_or_ge`, `Nat.mul_left_comm`, `Nat.mod_self`,
`Nat.gcd_comm`, `Nat.gcd_rec`, `Nat.gcd_zero_right`, `Int` `ediv`/`emod` lemmas.

**Reproducer.** `doc/repro/r3_core_gaps.lee`.

**Workaround.** leemath defines its own: `Leemath.Fin`, `Leemath.Function.*` (src/Leemath/
Function.lee, Finite.lee), `Leemath.Dvd` + global `∣`, `Leemath.Int.dvd`,
`Leemath.Nat.strong_induction`, gcd lemmas (src/Leemath/Divides.lee), `Nat.*` names
(src/Leemath/NatBasic.lee). If Lee adds them, leemath switches to Lee's and drops its copies
(note: leemath's global `∣` operator would clash with a core one).

**Status.** fixed in lee 1.4.17: `Std.Nat`, `Std.Function`, `Std.Fin`, `Std.Dvd`, `Std.Perm` (reproducer passes with those imports). leemath still uses its own copies; switching is a follow-up.

## 4. `omega` fails on products of literal subterms

**Request.** `omega` does not normalize `(0 + 1) * (0 + 1 - 1) = 0` or `(0 + 1) * c`, which
appear after `induction`/pattern matching (`Nat.zero + 1`). Wanted: fold literal subterms
(and `Nat.zero`/`Nat.succ n`) before linearizing.

**Reproducer.** `doc/repro/r4_omega_literal_mul.lee`.

**Workaround.** `decide`, or `rw [Nat.zero_add, Nat.one_mul, Nat.mul_one] at *` first.

**Status.** fixed in lee 1.4.16 (reproducer passes).

## 5. Instance fields: `by decide` breaks the kernel check; a theorem needs eta-expansion

**Request.** (a) A `by decide` proof in an instance field makes the kernel reject the whole
instance: "an abbrev may not list `unfolding`" (`doc/repro/r5a_decide_in_instance.lee`).
(b) A field whose type mentions the instance's own `0`/`1` refuses a theorem of the same type
("type mismatch `0 ≠ 1` … `0 ≠ 1`") but accepts `fun h => t h`
(`doc/repro/r5b_field_eta.lee`). Similarly `add_zero := Int.add_zero'` is refused while
`fun a => Int.add_zero' a` is accepted.

**Workaround.** Prove the field as a separate theorem and eta-expand it in the instance
(`zero_ne_one := fun h => int_zero_ne_one h`), see `Leemath.NumberTheory.intCommRing`.

Another workaround: `by show (0 : Rat) ≠ 1; exact …` (used in `tests/order.lee`).

**Status.** fixed in lee 1.4.17 (r5a, r5b pass).

## 6. `linarith` over `Int` fails on an equation with `Nat` casts

**Request.** `h2 : (x : Int) + a = y ⊢ (x : Int) = y - a` gives "the goal is not … over `Int`:
`Int.le (NatCast.natCast x) …`": after splitting `=` into two `≤`, the `≤` is not recognized
(`doc/repro/r6_linarith_int_cast.lee`).
Update: casts are not needed. Any `=` goal over `Int` fails the same way:
`h : x + y = 0 ⊢ x = 0 - y` (`doc/repro/r7_linarith_int_eq.lee`).

**Workaround.** `rw [← h2]; ring`.

**Status.** fixed in lee 1.4.17 (r6, r7_linarith_int_eq pass).

## 7. Typed `obtain ⟨…⟩ : T := e` is not parsed

**Request.** Lean's `obtain ⟨z, hz⟩ : ∃ z, x = z + 1 := ⟨x - 1, by omega⟩` (a pattern with a
type ascription) is used throughout lean-minilib; Lee reports "expected `:=`, found `:`".

**Reproducer.** `doc/repro/r7_typed_obtain.lee`.

**Workaround.** `have h' : ∃ z, x = z + 1 := …` then `obtain ⟨z, hz⟩ := h'`.

**Status.** fixed in lee 1.4.17 (r7_typed_obtain passes).

## 8. `ring` over `Int` hits the step limit inside a longer proof

**Observation (not reduced).** In `Fibonacci.cassini` (succ case, after several `rw`s, with the
induction hypothesis in context), `ring` on a degree-2 identity in two `Int` atoms failed with
"the elaborator's step limit was met (deterministic timeout)". The same goal as a standalone
theorem is proved by `ring` at once, so the budget seems shared with the rest of the proof.
To reproduce: replace `exact cassini_step _ _` in `src/Leemath/Fibonacci.lee` with `ring`.

**Workaround.** A separate lemma over plain `Int` variables (`Fibonacci.cassini_step`).

**Status.** fixed in lee 1.4.17.

## 9. `omega` cannot combine parity facts with an order fact

```lean
import Std.Arith
theorem t {a b : Nat} (h1 : a % 2 = 1) (h2 : b % 2 = 0) (h3 : a ≤ b) : a < b := by omega
-- error: `omega` could not prove the goal (too many case splits)
```

Same message for `a = b + c → a % 2 = 0 → b % 2 = 0 → c % 2 = 0` when `a`, `b`, `c` are
compound terms (`countInc L v`), and for goals with `(0 + 1) % 2` on one side.
**Workaround**: `by_cases e : a = b` (then `rw [e] at h1; omega` / `omega`), and stating the
arithmetic as small lemmas over variables (`Graph.lt_of_odd_of_even`, `Graph.even_of_add_eq`).

**Status.** fixed in lee 1.4.17.

## 10. `rw` closes the goal by evaluation, so the next tactic fails with "no goals left"

```lean
import Std.Arith
theorem t (l : List Nat) (h : l.length = 3) : l.length + 1 - 1 = 3 := by
  rw [h]
  omega   -- error: no goals left
```

`rw`'s closing `rfl` decides closed arithmetic (and `List.length (a :: l) = …` after
`unfolding`), unlike Lean's `rw`, whose `rfl` only uses reducible unfolding. Whether a proof
needs the next tactic depends on this, which makes ported proofs brittle.
**Workaround**: `all_goals omega` (or `all_goals rfl`) after such a `rw`.

**Status.** fixed in lee 2.0.0 (`rw` closes goals only by reducible `rfl`; leemath migrated with `LEE_FIXRW`).

## 11. `induction … with | @step y w _ h ih`: no way to name a constructor's implicit fields

```lean
inductive R : Nat → Nat → Prop where
  | refl (u : Nat) : R u u
  | step {u v w : Nat} : R u v → v + 1 = w → R u w
theorem t {u w : Nat} (h : R u w) : u ≤ w := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step x y z _ e ih => exact Nat.le_trans ih (by rw [← e]; exact Nat.le_succ y)
-- error: expected a name, found `@`
```

The implicit indices stay inaccessible (`v✝`), so they cannot be mentioned in `have`/`by_cases`.
**Workaround**: move the step into a separate lemma taking the hypotheses (implicit arguments are
then unified): `Graph.reach_erase_leaf_step`, `Graph.exists_unused_incident_step`.

**Status.** requested 2026-12-25 (found porting Graph/HallRamsey). Planned for lee v2.x.

## 12. `obtain ⟨a, -, b⟩` (clear pattern `-`) is not supported

```lean
theorem t (h : ∃ a b : Nat, a = b) : True := by
  obtain ⟨a, -, _⟩ := h   -- error: expected a name, found `-`
  trivial
```

**Workaround**: `_`.

**Status.** requested 2026-12-25 (found porting Graph/HallRamsey). Planned for lee v2.x.

## 13. Multi-line structure instances need commas

```lean
structure P where
  a : Nat
  b : Nat
def p : P :=
  { a := 1
    b := 2 }   -- error: expected `}`, found `:=`
```

Lean accepts fields separated by newlines. **Workaround**: `{ a := 1, b := 2 }` with commas.

**Status.** requested 2026-12-25 (found porting Graph/HallRamsey). Planned for lee v2.x.

## 14. `instance : DecidableEq T` is refused

```lean
inductive C where
  | a | b
instance : DecidableEq C := fun x y => by
  cases x <;> cases y
  · exact .isTrue rfl
  · exact .isFalse (fun h => by cases h)
  · exact .isFalse (fun h => by cases h)
  · exact .isTrue rfl
-- error: `DecidableEq` is not a class
```

**Workaround**: `instance (x y : C) : Decidable (x = y) := …` (`Prod.decEq'`, `Fin.decEq'`).

**Status.** requested 2026-12-25 (found porting Graph/HallRamsey). Planned for lee v2.x.

## 15. Elaborator `rfl` has no structure eta for pairs

```lean
theorem eta (e : Nat × Nat) : (e.1, e.2) = e := rfl   -- error: type mismatch
```

The kernel has structure eta (SKILL.md), the elaborator's unifier does not.
**Workaround**: `by cases e with | mk a b => rfl` (`Leemath.pair_eta`).

**Status.** requested 2026-12-25 (found porting Graph/HallRamsey). Planned for lee v2.x.

## 16. Core list library gaps (extends lee-requests #3)

Missing in Lee's core/`Std.List`, now in `src/Leemath/ListBasic.lee`: `List.Nodup` (with
`nodup_cons`, `nodup_append`, `Nodup.filter`, `Nodup.erase`, `Nodup.not_mem_erase`,
`Nodup.length_le_of_subset`), list inclusion `List.Subset` (leemath's global `⊆` is for
`Set`), `List.Perm` (`symm`, `length_eq`, `mem_iff`, `subset`, `filter`, `perm_cons_erase`),
`Decidable (a ∈ l)` for `DecidableEq α`, `DecidableEq (α × β)`, `mem_filter`,
`filter_cons_of_pos/neg`, `length_cons`/`head?_cons`/`tail_cons`/`foldr_cons` equations,
`getLast?` lemmas, `sum_cons` (`List.sum` is a `foldl`), `map_congr_left`, `length_pos_of_mem`.
`List.erase` is defined with `BEq` and there is no `LawfulBEq`, so every `erase` lemma needs a
lawful-`==` assumption (`Leemath.LawfulBEq`, with `Nat` and pair instances). Wanted: these
in `Std.List`, and a `LawfulBEq` class (or `erase` over `DecidableEq`).

**Status.** requested 2026-12-25 (found porting Graph/HallRamsey). Planned for lee v2.x.

## 17. `decide` cannot range over `Fin n` (no `Fintype`/bounded-∀ decidability)

Lean proves `cycleColor_no_mono` by `decide` on `∀ x y z : Fin 5, ¬MonoTriangle …`. Lee has no
`Decidable (∀ x : Fin n, p x)` (nor `∀ x, x < n → p x`).
**Workaround**: a Boolean checker `allBelow p n` with `allBelow_spec`, then
`by decide` on `allBelow … = true` with `unfolding allBelow cycleColor`
(`HallRamsey.cycleColor_no_mono_check`).

**Status.** requested 2026-12-25 (found porting Graph/HallRamsey). Planned for lee v2.x.

## 18. `omega` gives up on small `%`/`/` facts over unbounded variables

**Request.** These one-liners (all true, all over `Nat`, literal divisors only) fail with
"`omega` could not prove the goal (too many case splits)":

```lean
import Std.Arith
theorem a1 {p m : Nat} (hm : p - 1 = 2 * m) (h : m % 2 = 0) (hp : 2 ≤ p) : p % 4 = 1 := by omega
theorem a2 {f N : Nat} (hf : 0 < f) (hN : 4 * f - 1 = N) : N % 4 = 3 := by omega
theorem a3 {p : Nat} (h : p % 2 = 1) : (p - 1) / 2 + (p - 1) / 2 = p - 1 := by omega
```

Each needs only the division equations `x = k * (x / k) + x % k`, `0 ≤ x % k < k` for the literal
`k`, which omega already introduces; the failure looks like the "divisibility combined with
other facts over unbounded variables" gap of `SKILL.md` (related to lee-requests #9). In a
longer proof, unrelated hypotheses with `x * x % p` (nonliteral `p`) also made `omega` give up
where clearing them helped.

**Reproducer.** `doc/repro/r18_omega_mod_unbounded.lee`.

**Workaround.** Introduce the quotient by hand and rewrite: `have hk := Nat.div_add_mod m 2`,
`have e : p = 4 * (m / 2) + 1 := by omega`, `rw [e, mul_add_mod]` (QuadResidue
`mod_four_of_dvd_sq_add_one`, PrimeThree `exists_prime_mod_four_three`); a small lemma for
`a3` (SqrtOneMod `half_add_half`); `clear` unrelated hypotheses before `omega`.

More cases from the reciprocity port: `(8 * t + 1) % 4 = 1`, and `(2 * m + 1) % 4 = 1` from
`m % 2 = 0`.

**Status.** fixed in lee 2.3.0.

## 19. `linarith` over a non-`Rat` `Std.OrderedField`: `=` facts and the carrier's own `0`/`1`

**Context.** leemath now bridges its `LinearOrderedField` to `Std.LinOrdRing`/`Std.OrderedField`
(`src/Leemath/OrderBridge.lee`), and `linarith` proves pure inequality goals over it. This is
most of #1.

**Request.** (a) `=` hypotheses (and `=` goals) seem to be ignored:
`a + b = 1, a − b = 1 ⊢ a ≤ 1` gives "no contradiction from the linear facts".
(b) The class's own numerals (`0 : F` from `Zero F`, `1` from `One F`), which equal
`((0 : Int) : F)` / `((1 : Int) : F)` only after unfolding the bridge, give
"internal error (`ring` did not check the certificate)" (the same root cause as #2). The ideal
fix would let `linarith`/`ring` treat `Zero.zero`/`One.one` as the numerals when
`((0 : Int) : F) = 0` holds by `rfl` after instance unfolding, or accept a user-supplied
normalisation lemma.
(c) `nlinarith` over such an `F` does not prove `((0 : Int) : F) ≤ a * a`.

**Reproducer.** `doc/repro/r19_linarith_ordered_field_eq.lee` (needs leemath on the path;
`lee check` from the leemath root).

**Workaround.** (b) `rw [← intCast_zero, ← intCast_one] at *` before `linarith`; (a) none yet:
split equalities into `≤` by hand (`le_of_eq`).

**Status.** fixed in lee 1.4.17 (all three parts; reproducer passes).

## 20. `linarith` fails in a long context; the same step passes as a standalone lemma

**Request.** At the end of `GaussInt.euclidean_div` (about 30 hypotheses: Nat `norm`
inequalities, a `∀` hypothesis, Int equations with product atoms), `linarith` reports "no
contradiction from the linear facts". The goal follows from two hypotheses:
`h7 : 4 * M ≤ 2 * M` and `hpos2 : 0 < M`, with `M = normSq w * normSq w`. The same two facts
in a standalone lemma (`absurd_sq'`) pass. This looks like #8 (`ring` step limit): a search
or size limit hit by the unrelated hypotheses.

**Reproducer.** `doc/repro/r20_linarith_long_context.lee` (`lee check` from the leemath root).

**Workaround.** Move the last step into a small lemma (`GaussInt.absurd_sq`).

**Status.** fixed in lee 2.0.0 (reproducer passes).

## 21. Named argument refused for an implicit binder bound by a pattern

**Request.** For `def f : {n : Nat} → n = n → Nat | n, _ => n`, the call `f (n := 3) rfl`
fails with "function expected: `f rfl` has type `Nat`, too many arguments". The named argument
seems dropped, and `rfl` then counts as one argument too many. Lean accepts it.

**Reproducer.** `doc/repro/r21_named_arg_pattern_implicit.lee`.

**Workaround.** Use `@f 3 rfl`, or state the binder as `(n := …)` before the colon.

**Status.** fixed in lee 2.1.0.

## 22. Library gaps met while porting (Cauchy, Sylow, MobiusInversion, HarmonicPythag)

**Request.** Each item has a workaround in leemath, but core would remove the copies:
- `Subtype` (`{x // p x}`), with `.val`/`.property` and `attach`/`pmap`. Cauchy and Sylow
  use one-off structures (`Tuples`, `Subsets`) and a `pfilter` instead.
- `NeZero n` (Cauchy has a local `Cauchy.NeZero`).
- `List.Sublist` with `sublists` and its lemmas (SylowPrep defines `Sublist`).
- `List.sum` over any `Add`/`Zero` type, or at least over `Int`. Today it is Nat-only, so
  MobiusInversion adds `sumZL`, and RationalRoot adds `sumZ`.
- `Nat.log2` with `Nat.log2_spec`-style lemmas (HarmonicPythag defines `log2`).
- Lemmas for `List.filter`/`flatMap`: `filter_cons_of_pos/neg`, `mem_filter`, `length_filter_le`,
  `mem_flatMap`, `flatMap_cons`. The agents re-proved these, or avoided `filter` by using
  recursion.
- `List.range` lemmas (`mem_range`, `length_range`). MobiusInversion uses its own `rangeN`.
- `Decidable (m ∣ n)` for Nat (MobiusInversion adds the instance). v1.4.17's `Std.Dvd` may
  already cover it.

**Workaround.** Local definitions, as listed.

**Status.** requested 2026-12-26. Planned for lee v2.x.

## 23. `apply e ?_` drops the `?_` hole

**Request.** In `apply f (x := …) ?_ h`, an explicit `?_` argument should become a new goal, as
in Lean (and as `refine` already does). Lee 1.4.17 elaborates the term but the hole is neither a
goal nor solved: the next tactic reports "no goals left", and with no tactic after it the check
fails with "unsolved goal ?_". (Sound, only a usability bug.)

**Reproducer.** `doc/repro/r23_apply_hole.lee` (the `refine` example checks; the `apply`
example fails at `intro x` with "no goals left").

**Workaround.** Use `refine` instead of `apply` when the term has `?_` holes (done throughout
`src/Leemath/Limits.lee`, e.g. `refine tendsTo_congr (f := …) ?_ h`).

**Status.** fixed in lee 2.0.0.

## 24. `variable` instance binders attach to theorems that mention only some of their variables

**Request.** With `variable {F : Type} {X : Type} [C X F]`, a theorem that mentions `F` but not
`X` should not get `{X} [C X F]`. Lean includes an instance binder only when every variable it
mentions is used; Lee 1.4.17 includes it when any one is, so `X` becomes an extra implicit
argument that no caller can infer ("failed to synthesize instance `C ?m F`").

**Reproducer.** `doc/repro/r24_variable_inst_binders.lee`.

**Workaround.** No `variable {X : Type} [DistSpace X F]` section in `src/Leemath/Limits.lee`:
the theorems about `X → F` take `{X : Type} [DistSpace X F]` as explicit binders.

**Status.** fixed in lee 2.1.0.

## 25. `rcases h with a | a | a <;> rcases …` mixes up hypotheses

**Request.** Two three-way `rcases` chained by `<;>` give wrong contexts: in some branches a
hypothesis about the first variable appears again under the second pattern's name, and the
following `rw [h1, h2]` reports that it cannot find `x` even though `h1 : x = 1` is in context.

**Reproducer.** `doc/repro/r25_rcases_three_way.lee` (fails with
"`rw`: did not find an instance of the pattern x" and a context holding `h2 : y = 0` and
`h2 : x = 1`).

**Workaround.** No `<;>` after a three-way `rcases`: a case-analysis lemma over the three values
(`sign_elim` in `QuadReciprocityPrep.lee`), or nested `cases … with | inl | inr`.

**Status.** fixed in lee 2.1.0.

## 26. `rcases` with four or more alternatives

**Request.** `rcases h with h | h | h | h` on `A ∨ B ∨ C ∨ D` should give four goals, with
`h : A`, `h : B`, `h : C` and `h : D`, as in Lean. With lee 1.4.17 the third goal gets
`h : C ∨ D` (with a stale `h : B` beside it), and the fourth pattern is ignored. Bracketing the
pattern as `h | (h | (h | h))` does not help.

**Reproducer.** `doc/repro/r26_rcases_four_alts.lee` (fails: "`rw`: `s = 2 ∨ s = 3` is not
an equation").

**Workaround.** A chain of `by_cases h : s = 0`, `by_cases h : s = 1`, …, with `omega` for the last
case (`Bertrand.genProd_primeB_le_pow`, `Bertrand.succ_le_two_pow_div_four`).

**Status.** fixed in lee 2.1.0.

## 27. `omega` on nested disjunctions

**Request.** `omega` proves `s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3` from `s < 4`, but not the same goal
bracketed as `(s = 0 ∨ s = 1) ∨ (s = 2 ∨ s = 3)`. It should flatten nested `∨` goals.

**Reproducer.** `doc/repro/r27_omega_nested_or.lee` (fails: "`omega` could not prove either
side of the `∨` from the negation of the other").

**Workaround.** Keep goals right-nested, or split by `by_cases`.

**Status.** fixed in lee 2.1.0.

## 28. More library gaps (Bertrand)

**Request.**
- Lee has no `Nat.sqrt`; `Bertrand.isqrt` (search from above, with `isqrt_mul_self_le` and
  `lt_succ_isqrt_mul_self`) replaces it. A `Std.Nat` square root would help later ports.
- Several core `Nat` lemmas used by lean-minilib are missing (`Nat.mul_le_mul`,
  `Nat.pow_le_pow_right`, `Nat.div_eq_of_lt_le`, `Nat.lt_two_pow_self`, `Nat.min_eq_right`); they
  are proved in `BertrandPrep.BertrandPrep` (`mul_le_mul'`, `pow_le_pow_right'`,
  `div_eq_of_bounds`, `lt_two_pow`, `min_eq`).

**Workaround.** Local proofs, as listed.

**Status.** fixed in lee 2.3.0.

## 29. A failing `rw` inside `try`/`first`/`repeat` leaks its instance metavariable

**Request.** When a `rw` fails inside `try` (or in a failing `first` branch, or in the last
round of `repeat`), its unsolved instance metavariables should be discarded with the failed
branch. Today they stay behind, and the theorem is refused with "failed to synthesize instance"
although every goal was closed.

**Reproducer.** `doc/repro/r29_try_mvar_leak.lee`:

```lean
class C (α : Type) where
  z : α

theorem c_eq {α : Type} [C α] : (C.z : α) = C.z := rfl

theorem t (n : Nat) : n + 0 = n := by
  try rw [c_eq]
  omega
```

fails with "failed to synthesize instance `C (?m4 n)`".

**Workaround.** Give the rule its type arguments so nothing is left to infer
(`try rw [← CommRing.intCast_zero (R := R)]` in the `mat_ring R` macro of `Leemath.Matrix`;
`repeat rw [transpose_apply A]`).

**Status.** fixed in lee 2.1.0.

## 30. `rw … at h` cannot infer the rule's arguments when `h` contains an instance-using lambda

**Request.** `rw [List.nil_append] at h` should work when `h : P ([] ++ l) ([] ++ l.map (fun s
=> g s))` comes from `have h := P.mk [] l` and `g` needs an instance. Today it fails with
"`rw`: could not infer every argument of the rule" (the reported type is that of an instance
metavariable, not of `List.nil_append`).

**Reproducer.** `doc/repro/r30_rw_lambda_instance.lee`:

```lean
class C (α : Type) where
  op : α → α

def g {α : Type} [C α] (a : α) : α := C.op a

inductive P {α : Type} [C α] : List α → List α → Prop
  | mk (pre l : List α) : P (pre ++ l) (pre ++ l.map (fun s => g s))

theorem t {α : Type} [C α] (l : List α) : P l (l.map (fun s => g s)) := by
  have h := P.mk [] l
  rw [List.nil_append, List.nil_append] at h
  exact h
```

**Workaround.** Give the rule's arguments explicitly
(`rw [List.cons_append p pre (pv :: rest), …] at h` in `GaussElim.RowOp.cons` and
`GaussElim.echelon_exists`).

**Status.** fixed in lee 2.4.0.

## 31. `variable` instances are not in scope in `inductive` and `structure` declarations

**Request.** With `variable {α : Type} [C α]`, the constructors of an `inductive` (and the
fields of a `structure`) should see the instance, as `def`s do. Today `c ≠ 0` in a constructor
fails with "failed to synthesize instance `OfNat α 0`" while the same `c ≠ 0` in a `def` right
above it elaborates.

**Reproducer.** `doc/repro/r31_inductive_variable_inst.lee`:

```lean
class C (α : Type) where
  z : α

instance {α : Type} [C α] : OfNat α 0 := ⟨C.z⟩

variable {α : Type} [C α]

def q (c : α) : Prop := c ≠ 0

inductive P : List α → Prop
  | mk (c : α) (hc : c ≠ 0) : P [c]
```

**Workaround.** Repeat the binders on the declaration
(`inductive RowOp {F : Type} [Field F] {n : Nat} : …` in `GaussElim`,
`structure Basis {L : Type} [Field L] (F : Subfield L) …` in `FieldExt`).

**Status.** fixed in lee 2.1.0.

## 32. A `variable` mentioned only in a proof body becomes an argument of the theorem

**Request.** A `variable {n : Nat}` should be included in a theorem only when its statement
needs it. Today it is also included when `n` occurs only in the proof, even as a pattern
variable that shadows it (`| n + 1 => by … n …`), so the theorem gets an extra implicit `n`
that no use can infer ("could not infer an implicit argument of type `Nat`").

**Reproducer.** `doc/repro/r32_variable_body_capture.lee`:

```lean
variable {n : Nat}

theorem f : (m : Nat) → m + 0 = m
  | 0 => rfl
  | n + 1 => by
    have h : n + 0 = n := by omega
    omega

example : (3 : Nat) + 0 = 3 := f 3
```

**Workaround.** Use a different name for the pattern variable (`| m + 1, sys => …` in
`GaussElim.echelon_exists`).

**Status.** fixed in lee 2.1.0.

## 33. A pi binder in an inductive's type captures a `variable` of the same name

**Request.** With `variable {n : Nat}`, the declaration
`inductive Foo : (n : Nat) → n = n → Prop | zero : Foo 0 rfl` makes `Foo` take the section
variable `n` as an extra implicit argument. The `n` in its type is the bound pi binder, not the
variable. Each use then fails with "could not infer an implicit argument of type `Nat`". This
is new in 2.1 (the variable rules of #24/#31/#32). Free occurrences should be computed after
binding, as Lean does.

**Reproducer.** `doc/repro/r33_inductive_binder_captures_variable.lee` (fails on 2.2.0).

**Workaround.** Rename the binder (`GaussElim.Echelon` uses `(k r : Nat) → Sys k F → Prop`).

**Status.** fixed in lee 2.4.0.

## 34. `linarith` over a non-`Rat` ordered field: numeral division, and `One.one`

**Request.**
- (a) Over a `Std.OrderedField` instance other than `Rat`, `x / k` for a numeral `k` should
  be handled like over `Rat` (as `x * k⁻¹`, with `k * k⁻¹ = 1` from `mul_inv_cancel`). Today it
  is an atom, so `a < b ⊢ a < (a + b) / 2` fails. Midpoints are everywhere in the analysis
  modules.
- (b) `One.one` (what `npow_zero` leaves) should be read as `1`.

**Reproducer.** `doc/repro/r34_linarith_field_div_one.lee` (both parts fail on 2.4.0).

**Workaround.**
- (a) Multiply out by hand with `div_mul_cancel`, then call `linarith` on the products.
- (b) `rw [zero_mul, add_zero]; exact le_refl _`, or `show … 1 …`.

**Status.** fixed in lee 2.7.0.

## 35. An instance field given a theorem with an instance-implicit argument fails

**Request.** In an instance, a proof field given as a bare theorem whose implicit type and
instance arguments must come from the field's expected type is refused. The error is
"failed to synthesize instance `C (?m …)`". The instance argument is synthesized before the
implicit type is unified with the expected type. Lean unifies with the expected type first.

This is a variant of lee-requests #5b. There the error is a type mismatch. Here the
instance-implicit argument fails.

**Reproducer.** `doc/repro/r35_field_implicit_inst.lee` (fails with lee 2.4.0):

```lean
theorem w_ne {α : Type} [C α] : (0 : W α) ≠ ⟨true⟩ := …
instance {α : Type} [C α] : P (W α) where
  zero := 0
  one := ⟨true⟩
  zero_ne_one := w_ne      -- failed to synthesize instance `C (?m3 α _inst)`
```

In leemath it showed up as `zero_ne_one := matZero_ne_one` in `Matrix.matRing`
(`CayleyHamilton.lee`).

**Workaround.** Eta-expand the field: `zero_ne_one := fun h => matZero_ne_one h`. This is the
same workaround as #5.

**Status.** fixed in lee 2.8.0.

## 36. Goals in `| m + 1 =>` arms show `Nat.succ m`

**Request.** In a match/induction arm `| m + 1 => …`, show the goal with `m + 1` (as Lean does), not `Nat.succ m`. Lemmas stated with `m + 1` do not `rw` until a `show` restates the goal.

**Workaround.** `show … (m + 1) …` first.

**Status.** improvement idea 2026-12-26 (CayleyHamilton port).

## 37. `unfold f at h1 h2`: allow several locations

**Request.** `unfold P at h1 h2` is refused with "this tactic takes one location". Lean
accepts several locations (and `⊢`), as `rw … at h1 h2` does. The error is also reported at
the *next* tactic's position, not at the `unfold` line, which makes it hard to find.

**Reproducer.** `doc/repro/r37_unfold_locations.lee` (fails on 2.4.0).

**Workaround.** One `unfold … at h` line per hypothesis (`RealAnalysis.rolle`,
`cauchy_mvt`, and most `SeqTendsTo` proofs in `Sequence`/`Series`).

**Status.** fixed in lee 2.8.0.

## 38. `rw` does not match an inherited accessor against the parent's accessor

**Request.** In a class `D extends C`, inside `namespace D` the name `inv` resolves to the
inherited accessor `D.inv`. A lemma stated there (for example `Order.lee`'s `inv_le_inv`, which
shows `LinearOrderedField.inv`) cannot then be rewritten with a lemma about `C.inv`
(`Field.inv_inv`): `rw` reports "did not find an instance of the pattern `C.inv (C.inv ?x)`",
although `D.inv x` unfolds to `C.inv x` and `exact`/`show` accept the two as equal. `rw`
should match up to these accessor unfoldings (they are reducible projections).

**Reproducer.** `doc/repro/r38_accessor_rw.lee` (fails on 2.4.0).

**Workaround.** Restate the hypothesis with a type ascription in the parent's terms before
rewriting: `have h : Field.inv (natCast n + 1) ≤ Field.inv (Field.inv ε) := inv_le_inv …`
(`Sequence.seq_inv_nat`).

**Status.** fixed in lee 2.7.0.

## 39. Small core lemmas missing: `Or.resolve_left`, `List.cons_ne_nil`

**Request.** Add `Or.resolve_left` / `Or.resolve_right` to the prelude and `List.cons_ne_nil`
to `Std.List` (Lean has both; ported code uses them often).

**Reproducer.** `doc/repro/r39_core_list_or.lee` ("no field or function").

**Workaround.** `(h).elim (fun h' => absurd h' hnm) id`; a local
`Stats.cons_ne_nil a l : a :: l ≠ [] := fun h => by cases h` (`Leemath.ListBasic` has its own
copy under another namespace).

**Status.** fixed in lee 2.8.0.

## 40. `lee check` stops at the first failing declaration

**Request.** Report every failing declaration in a file (as Lean does), not only the first.
A failing theorem could be added as if proved (marked failed) so that later declarations still
elaborate.

**Reproducer.** `doc/repro/r40_first_error_only.lee`: two independent false `rfl`
theorems; `lee check` prints one error.

**Workaround.** Fix one error per run. Porting `DiscreteProb.lee` (about 40 theorems) took 8
check runs of 10–35 s each, and every run surfaced exactly one independent error.

**Status.** fixed in lee 2.8.0 (`lee check --all-errors`).

## 41. Improvement ideas from the analysis and probability ports

- **`show T unfolding f from rfl` inside a proof.** Each opaque `def` needs a separate top-level
  equation lemma (`expectation_def`, `p_cond_eq`, `uniform_eq`, …) before a proof can see its
  body. An inline `unfolding` on `show`/`have` would remove most of these. (Same gap as the
  `have … unfolding` note in `doc/porting.md`.)
- **Opaque `List.map` / `List.length` / `List.foldr`.** Lean's `show f x + listSum (xs.map f) = …`
  steps become `rw [List.map_cons, listSum_cons, length_cons]` chains, and `length_nil`,
  `length_cons` and `foldr_cons` must be restated (with `unfolding`) in each library that
  needs them. Shipping `List.length_nil/cons` and `List.foldr_nil/cons` in `Std.List` would help.
- **`rw` with an uninstantiated lemma picks the first occurrence in pre-order, as Lean does**, so
  `rw [mean_eq, mean_eq]` on `mean (map (fun x => … mean xs …) xs) = …` rewrites the inner
  `mean xs` the second time. This is correct behaviour, but a hint in the "did not find an
  instance" error naming the instance the previous rewrite chose would have saved a round trip.

2. **Two terms that print the same, but `rw` treats as different.** In the `zero` case of
   `Series.harm_pow_two`, after `rw [e, partialSum_succ, partialSum_zero_eq, harm_eq,
   natCast_zero]` (with `e : 2 ^ 0 = 0 + 1`) the goal prints as
   `1 + 0 * inv (1 + 1) ≤ 0 + inv (natCast 0 + 1)`: `natCast_zero` rewrote the `natCast 0`
   that came from the induction variable but not the one inside `harm`, and a second
   `rw [natCast_zero]` finds no instance. A smaller example built the same way (a def unfolded at
   a literal `0`, next to the induction variable) does *not* show it, so the cause is unclear;
   the scratch file is `/private/tmp/claude-502/s/872751992311/scratchpad/ra/harm_zero_rw.lee`
   (imports `Leemath.Series`). The goals print identically, so the difference cannot be seen.
   A `set_option pp.all`-style display (implicit arguments, instances, `Nat.zero` vs `0`)
   would make such mismatches quick to diagnose. Workaround: prove the inner fact as a
   separate `have` (`harm 0 = 1`) and `show` the goal first.
3. **`linarith` over `Real` with numerals and `inv`.** lee-requests #34 already covers `x / 2`.
   A related, common pattern: `Field.inv (1 + 1)` (Order's `half`) and `Field.inv (0 + 1)` are
   atoms, so facts like `inv (0 + 1) = 1` need a helper lemma (`Series.inv_zero_add_one`).
   Normalising `inv` of a numeral sum to a rational coefficient would make `half`-heavy proofs
   (IVT, Darboux, Heine–Cantor) shorter.
4. **The `grind [abs]` idiom.** Every `grind [abs]` of the original became `abs_lt_mp` /
   `abs_lt_mpr` / `abs_sub_lt_of_lt` plus `linarith`. A `linarith` preprocessing option that
   splits `abs t < e` hypotheses (and `abs t < e` goals) into the two linear facts would turn most
   of these into one-liners.

**Status.** improvement ideas, 2026-12-26.

## 42. `linarith` compares atoms up to bound-variable names

**Request.** `linarith` (over `Real` through `OrderBridge`) treats two atoms that differ only in
the names of bound variables as different: `partialSum (fun k => v (a + k)) c` and
`partialSum (fun i => v (a + i)) c` are two atoms. Atoms should be compared up to
α-equivalence (de Bruijn indices).

**Reproducer.** `doc/repro/r42_linarith_lambda_atoms.lee` (fails on 2.4.0; the same goal
with the hypothesis written with `fun i` passes).

**Workaround.** Use the order lemma directly (`le_add_of_nonneg_right`), or state the
hypothesis with a type ascription that uses the goal's binder names.

**Status.** fixed in lee 2.9.0 (per lee; leemath still on 2.8, not yet verified here).

## 43. `linarith` atoms: an inherited accessor and the parent's accessor differ

**Request.** Same root as lee-requests #38 (there for `rw`), but in `linarith`: a fact from an
`Order.lee` lemma shows `LinearOrderedField.inv x`, the goal shows `Field.inv x`, and `linarith`
treats them as two atoms although they are defeq by reducible projections. Atoms should be
compared after unfolding such accessors (or normalised to the parent's accessor).

**Reproducer.** `doc/repro/r43_linarith_accessor_atoms.lee` (fails on 2.4.0).

**Workaround.** Restate each such fact with a type ascription in `Field.inv` terms:
`have h : 0 < Field.inv x := inv_pos hx` (`InvSquares.partialSum_invSq_le`).

(Also reported by the calculus port. The linarith side of #38.)

**Status.** fixed in lee 2.9.0 (per lee; leemath still on 2.8, not yet verified here).

## 44. Goals keep β-redexes `(fun t => e) a`; `ring` and `rw` do not see through them

**Request.** When a function-valued argument is instantiated with a lambda (the implicit `f''`
of `taylor2`, the `f` of `PosAtTop f`, `HasDerivAt f`, `ContinuousOn f` after `unfold`), the
goal keeps the redex `(fun t => e) a`. `ring` treats the redex as an opaque atom, and `rw [h]`
finds no instance of `h`'s left side inside it. Lean β-reduces when it instantiates (`headBeta`
in `instantiateMVars`) and `ring`/`rw` work on the reduced form. Either β-reduce goals after
`unfold`, `intro` and `refine`, or let `ring`/`rw` (and `linarith`'s atom collection) reduce
β-redexes first.

**Reproducer.** `doc/repro/r44_beta_redex.lee` (fails on 2.4.0 at the `ring` example; the
`rw` example fails too when checked on its own, see lee-requests #40).

**Workaround.** `show` the β-reduced goal first, then `ring`/`rw`
(`Exp.taylor_partialSum`, `PolyCalculus.const_pos`, `Integral.integral_approx`,
`Integral.integral_add_interval`). When a lemma's derivative argument must stay a redex for
higher-order unification (`taylor2`'s `f''`), state the derivative fact with the redex and
prove it with `refine deriv_eq_of … ?_; show …; ring`.

**Status.** fixed in lee 2.9.0 (per lee; leemath still on 2.8, not yet verified here).

## 45. Library gaps

**Request.** Add Lean's `Nat.gcd_pos_of_pos_right`/`_left`, `Nat.eq_of_mul_eq_mul_left`,
`Nat.div_mul_cancel`, `Nat.coprime_div_gcd_div_gcd` and a small `Nat.Coprime` API
(`Coprime.symm`, `Coprime.mul_right`, `Coprime.eq_one_of_dvd`) to `Std` (extends
lee-requests #3/#22/#28). `Minilib/SqrtIrrational.lean` is written entirely in these terms.

**Reproducer.** `#check @Nat.gcd_pos_of_pos_right` and `#check @Nat.eq_of_mul_eq_mul_left`
report "no field or function" on 2.4.0.

**Workaround.** Write `x = g·a`, `y = g·b` with `Leemath.Nat.dvd_iff`, get `gcd a b = 1`
from core `Nat.gcd_mul_right` and `Nat.eq_of_mul_eq_mul`, and use `Divides`' `coprime_mul`,
`dvd_gcd`, `dvd_one` (`SqrtIrrational.sq_of_mul_self_eq`).

**Request.** Lean core has `List.Pairwise` (with `pairwise_cons`, `pairwise_append`,
`pairwise_singleton`, `Pairwise.imp`), the `List.mergeSort` lemmas `mem_mergeSort` and
`pairwise_mergeSort`, and `Classical.axiomOfChoice`. Lee 2.4.0 has `List.mergeSort` but no
lemma about it, and neither `List.Pairwise` nor `Classical.axiomOfChoice` (`List.append_of_mem`
and the `mem_*` lemmas do exist).

**Reproducer.** Not a bug; `#check @List.Pairwise` and `#check @Classical.axiomOfChoice` fail on
2.4.0 (with `import Std.List` and `import Std.Classical`).

**Workaround.** `Integral.lee` defines its own `Sorted : List Real → Prop` (the same unfolding as
`List.Pairwise (· ≤ ·)`), `sorted_append`, and an insertion sort `sortR` with `mem_sortR` and
`sorted_sortR`; this is a statement change (every `List.Pairwise (· ≤ ·) l` is `Sorted l`).
`HeineBorelCover` and `Topology` build the chosen sequence as
`⟨fun N => Classical.choose (hx N), fun N => Classical.choose_spec (hx N)⟩`.

**Status.** requested 2026-12-26 (library).

## 46. Improvement ideas from the calculus and inequality ports

1. **`linarith` atom normalisation** (A and B above) cost the most time in this batch: the
   failure message prints both atoms identically or nearly so (`fun k` vs `fun i`,
   `LinearOrderedField.inv` vs `Field.inv`). Until atoms are compared up to α-equivalence and
   accessor unfolding, a hint in the error listing atoms that are defeq but were kept apart
   would make the cause obvious.
2. **`#check` stops at the first unknown name** (as in lee-requests #40): probing four core
   lemma names took four runs of the whole import chain (about 15 s each). Reporting every
   failing `#check` in a file would make API exploration one run.
3. **Anonymous `fun` against an `if_neg` argument.** `rw [if_neg (fun h => hA h.right)]`
   fails with "no field `right` for `h` of type `?m`": the binder type is not taken from the
   goal's `if` condition. It needs `(fun (h : c a = c x ∧ a ∈ A) => …)`. Postponing the
   lambda until `rw` has matched the pattern (as Lean's elaborator does with postponed
   problems) would avoid the annotation.
4. **Equation lemmas for every opaque `def`.** Each of these modules needed 2–8
   `*_eq`/`*_cons`/`*_nil` lemmas (`invSq_eq`, `tri_succ`, `enum_succ`, `step_eq`, `diag_eq`,
   `e_eq`, `phi_eq`, `dotN_eq`, `pairSeq_eq`, `wExpect_cons`, `cellNum_cons`, …). Generating
   `f.eq_1 …` lemmas per arm automatically (Lee already has `f.eq_def` for term bodies)
   would remove most of this boilerplate (same as the `show … unfolding` idea in #41).

1. **`linear_combination`** (or `linarith` multiplying equation hypotheses by monomials). Many
   steps need a field identity such as `x * inv x = 1` inside a product
   (`(n + 1) * inv (n + 1) = 1` in `Exp.deriv_expTerm`, `Integral.unif_last`,
   `Contraction.contraction_fixed`). The workaround is three steps every time: state the
   difference as a multiple of `x * inv x − 1` and prove it with `ring`, `rw [mul_inv_cancel]`
   in it, then `linarith`. `linear_combination e₁ * h₁ + e₂ * h₂` would make this one line, as
   in Mathlib.
2. **`field_simp` for any `LinearOrderedField`** (it exists for `Rat` only). It would remove most
   of the `inv` bookkeeping above.
3. **`lee report` speed**: it re-elaborates the whole import chain each time (about 15 s per
   module here, nine modules took over two minutes). Reusing the proof cache, or accepting
   several files in one run, would help.

**Status.** improvement ideas, 2026-12-26.

## 47. Regression in 2.6/2.7: a `by linarith` argument runs before the expected type is known

**Request.** `div_pos (by linarith) hdpos` elaborates `by linarith` before `div_pos`'s carrier
and instance are unified with the expected type, then fails with "failed to synthesize
instance `Leemath.CommRing ?m`". This only happens when the context holds a division fact
(`hδ5`). It checks on 2.4.0 and fails on 2.7.0. Lean postpones tactic blocks until the
expected type is known.

**Reproducer.** `doc/repro/r47_linarith_arg_before_unify.lee` (2.4.0 ok; 2.7.0 and 2.8.0 error).

**Workaround.** Ascribe the argument: `(by linarith : (0 : Real) < 2 - L * L)`
(`Real.sqrt2_not_lt`).

**Status.** fixed in lee 2.9.0 (per lee; leemath still on 2.8, not yet verified here).

## 48. Transparency change in 2.6 (structure eta, #15) breaks proofs

**Request.** Since #15, `rw [natExt_lt G k.isLt]` closes `G ⟨k.val, k.isLt⟩ = G k` by `rfl`,
so the following `have`/`rw` fails with "no goals left". The new behaviour is right. The 2.6/2.7
release notes said proofs checking on 2.4/2.5 would still check, but this one does not. Please
call out changes like this, which change what `rw`'s closing `rfl` accepts, in the release
notes (as agreed for #6 in the improvement list).

**Reproducer.** `doc/repro/r48_rw_closes_after_eta.lee` (2.4.0 ok; 2.7.0 and 2.8.0 "no goals left").

**Workaround.** `exact natExt_lt G k.isLt` (`FieldExt.natExt_val`).

**Status.** reported 2026-12-26 (not a bug; release-notes request).

## 49. Improvement ideas from the geometry and complex ports

- **`lee check` reports only the first failing declaration.** One check of a 700-line file takes
  15–20 s, so each error costs a full round. Reporting every failing declaration, as `lee lsp`
  does, would save many rounds.
- **A `rw [...]` list inside a term-mode `by` cannot continue on the next line.** In
  `⟨…, Or.inl (by rw [a, b,` newline `c])⟩`, the continuation `c])⟩` is rejected as "not
  indented enough". Workaround: a separate `have`.
- **`rw` cannot match `Fin (Nat.succ n)` against `Fin (n + 1)`.** In a theorem defined by arms
  (`| n + 1, e => …`), `e : Fin (Nat.succ n) → L`, and `rw [combo_pad_zero]` (stated for
  `Fin (n + 1)`) fails with "could not infer every argument". Workarounds: `exact (lemma e c).trans h`
  or `refine (lemma e _).trans ?_`. Showing the arm's binder types as `n + 1` would avoid this.
- **In a generic `[Field L]` section, `rw [one_mul]` / `zero_mul` / `add_zero` failed** ("did not
  find `1 * ?m`") right after other rewrites succeeded, while `Ring.one_mul` etc. work. The
  error does not say which constant the name resolved to. Naming the resolved constant in `rw`
  failures would help.
- **Missing `Nat` lemmas:** `Nat.eq_zero_of_mul_eq_zero`, `Nat.le_add_left`, `Nat.le_add_right`
  (worked around with `Nat.mul_pos` + `omega`, and `by omega`).
- **No `generalize` tactic** (the original `circumcenter_exists` uses it): the Cramer solution is
  written out in full instead.
- **`Int` goals in `omega`:** `0 ≤ ((n : Nat) : Int)` is not proved by `omega`. Use
  `Int.natCast_nonneg`, `Int.natCast_pos` + `linarith`, or `decide` for closed goals.
- **`subst` left an unfolded `Add.rec … Ring.toAdd …` term** in `Geometry.quad_mul_mem` on
  2.4.0, which `ring` could not read. Workaround: `rw [hy]`. No small reproducer fails, and the
  candidate passes on 2.7.0, so this is only a note.

**Status.** improvement ideas, 2026-12-26.

## 50. `rw` cannot instantiate a rule whose left side has a lambda `fun x => g (f x)`

**Request.** `rw [pre_comp]`, where `pre_comp f g V : pre (fun x => g (f x)) V = pre f (pre g V)`,
fails with "could not infer every argument of the rule". Every argument occurs in the goal's
subterm, and the pattern `fun x => ?g (?f x)` can be solved by first-order matching under the
binder, as Lean does. The error also prints a confusing type that mixes the rule's binders
with the goal's hypotheses.

**Reproducer.** `doc/repro/r50_rw_lambda_pattern.lee` (fails on 2.8.0).

**Workaround.** Give the arguments: `rw [pre_comp f g V]` (`GenTopology.continuous_comp`).

**Status.** fixed in lee 2.10.0 (per lee; leemath still on 2.8, not yet verified here).

## 51. `rw [if_pos h]` misses an `if` whose condition has its own `Decidable` instance

**Request.** An equation lemma for `def ind (A : Set Ω) x := if x ∈ A then 1 else 0` was
elaborated under `open Classical`, so instantiating it at `A := fun y => n < f y` leaves
`propDecidable (…)` in the goal. `if_pos hm` then synthesizes `Nat.decLt` instead, and `rw`
reports "did not find an instance". `rw` should match `ite` up to its `Decidable` argument,
since any two instances of one `Prop` are equal, or leave that argument as a metavariable.

**Reproducer.** `doc/repro/r51_if_pos_decidable.lee` (`ok` checks, `bad` fails on 2.8.0).

**Workaround.** Prove `indicator_of_mem`/`indicator_of_not_mem` once over a variable set
(`OptStop.lee`).

**Status.** fixed in lee 2.10.0 (per lee; leemath still on 2.8, not yet verified here).

## 52. Misleading error for a dotted name whose declaration failed

**Request.** With `--all-errors`, using `Q.g` after the declaration `Q.g` failed reports
"no field or function `g` for `Q`", reading the name as field access. It should say that
`Q.g` failed to check.

**Reproducer.** `doc/repro/r52_failed_dotted.lee` (the second error is the misleading one).

**Status.** fixed in lee 2.10.0 (per lee; leemath still on 2.8, not yet verified here).

## 53. Improvement ideas from the trig, functional-analysis and complex ports

- `fun e => h e.symm` passed to `if_neg` inside `rw [...]`: the binder type is still a
  metavariable when `.symm` is resolved (InnerProduct.bessel). Postponing it until the rule
  is unified would fix this.
- Missing from core/Std: `List.attach`, `List.mem_filter`, `mem_attach`
  (GenTopology's finite subcovers had to be rewritten as inductions).
- No `generalize`, no tactic `let`/`set` (Trig energy method, TaylorN, JensenN).
- `simp only [← lemma] at h` under a binder.
- No `trace_state` to print the goal mid-proof.
- `Std.Nat` cannot be imported next to `Leemath.NatBasic` because its names are already
  declared. This is a leemath cleanup on our side: drop NatBasic's duplicates.
- A bare `min` on `Nat` inside `namespace Leemath` resolves to `LinearOrderedField.min`
  (perhaps fixed by v2.9's resolution by type).
- `ring`/`linarith` after a goal that `rw` already closed could warn instead of erroring
  ("no goals left"). That would make `rw …; ring` robust across versions.
- A `field_simp`-like step: the originals' `grind` hides many `x * inv y * y = x`
  identities.

**Status.** improvement ideas, 2026-12-26.
