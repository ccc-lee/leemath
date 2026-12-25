# Porting lean-minilib to Lee: conventions and pitfalls

Source: `/Users/Shared/ccc/project/lean/lean-minilib/Minilib/X.lean` → `src/Leemath/X.lee`
(module `Leemath.X`, namespace `Leemath`, same sub-namespaces as the original). Read
`/Users/Shared/ccc/2027/lee/skills/lee/SKILL.md` first. Check a file with
`lee check src/Leemath/X.lee` (from the repo root, imports of `Leemath.*` resolve through
`lee.toml`). Add `import Leemath.X` to `src/Leemath.lee` and a test in `tests/`.

## What leemath already provides

- `Leemath.Logic`: `em`, `by_contra`, `dne`, `not_not`, `not_forall`, `not_imp`, … (classical via
  `Std.Classical`; axioms `propext`, `Classical.choice`).
- `Leemath.NatBasic`: `Nat.sub_zero`, `pow_zero`, `pow_succ`, `pow_add`, `pow_mul`, `mul_pow`,
  `one_pow`, `le_total`, `lt_or_ge`, `mul_left_comm`, `mod_self`, `pow_le_pow_left`, ….
- `Leemath.Divides`: class `Leemath.Dvd` with global notation `a ∣ b` (Nat: `Std.Gcd`'s `Nat.dvd`;
  Int: `Leemath.Int.dvd`). Lemmas in `Leemath.Nat` (open it: `open Leemath.Nat`): `dvd_iff`,
  `dvd_intro c h`, `dvd_refl`, `dvd_trans`, `dvd_add`, `dvd_add_right`, `dvd_sub`,
  `dvd_mul_right/left`, `dvd_mul_of_dvd(_right)`, `le_of_dvd`, `pos_of_dvd_of_pos`, `dvd_one`,
  `dvd_iff_mod_eq_zero`, `mod_eq_zero_of_dvd`, `dvd_of_mod_eq_zero`, `dvd_mod_iff`, `dvd_pow`,
  `pow_dvd_pow`, gcd: `gcd_dvd_left/right`, `dvd_gcd`, `gcd_comm`, `gcd_rec`, `gcd_zero_left/right`,
  `gcd_one_left/right`, `dvd_of_dvd_mul_coprime`, `coprime_mul`. `Leemath.Int`: `dvd_iff`,
  `dvd_intro`, `dvd_add`, `dvd_sub`, `dvd_trans`, `dvd_mul_of_dvd`, `natCast_dvd`.
  Strong induction: `Leemath.Nat.strong_induction (P := …)` (no `induction … using`).
- `Leemath.Algebra`: `Monoid`, `Group`, `Ring`, `CommRing`, `Field` (fields as in minilib),
  `npow`, `Ring.sq`. **`ring` works over any `Leemath.CommRing`** (bridge `CommRing.toStd`);
  it replaces `ring_ac`/`grind` for ring identities. If the goal has the class's `0`/`1`,
  first `rw [← CommRing.intCast_one, ← CommRing.intCast_zero]` (lee-requests #2).
- `Leemath.Binomial`: `choose`, `nsmul`, `sumRange` (+ `_zero`, `_succ`, `_shift`, `_add`,
  `_congr`, `mul_sumRange`), `binomial`, `term`/`term_eq`, `succ_mul_choose`.
- `Leemath.NumberTheory`: `Prime` (`prime_def`, `Prime.two_le`, `.pos`, `.eq_one_or_self`),
  `fact` (`fact_zero`, `fact_succ`, `fact_pos`, `dvd_fact`), `exists_prime_dvd`,
  `exists_prime_gt`, `prime_two`, `euclid_lemma`, `no_sqrt_prime`, `prime_dvd_choose`,
  `fermat_little` (Nat form `p ∣ a ^ p - a`), `fermat_little_int`; `Int` is a
  `Leemath.CommRing` (`intCommRing`); `natCast_pow : ((a ^ n : Nat) : Int) = npow (a : Int) n`
  (Lee's `Int` has no `^`).
- `Leemath.Set` (`Set α := α → Prop`, `∈`, `⊆`, `∪`, `∩`, `\`, `Set.empty`, `Set.univ`,
  `mem_union`…), `Leemath.Function` (`Function.Injective` …, `Fn.Bijective`, `cantor`),
  `Leemath.Finite` (`Leemath.Fin`, `pigeonhole`).

## Lee differences that bite

- **Definitions are opaque.** Never `show`/`rfl` through a `def`; state equation lemmas
  `theorem f_zero : f 0 = … unfolding f := rfl` (or `rw [f]` for defs by arms, which fails for
  defs with instance arguments in a `variable` section: use `unfolding … := rfl`). `abbrev` unfolds.
  `have … unfolding` is not allowed: make a top-level lemma.
- `Nat` lemma names differ: check with `#check @Nat.x` in a scratch file. Missing ones go into
  `src/Leemath/NatBasic.lee`. `Nat.lt_irrefl`, `Nat.le_antisymm`, `Nat.mul_comm`, `Nat.mul_assoc`,
  `Nat.add_comm`, `Nat.succ_mul`, `Nat.mul_succ`, `Nat.add_sub_cancel`, `Nat.sub_add_cancel`,
  `Nat.div_add_mod`, `Nat.mod_lt`, `Nat.mod_eq_of_lt`, `Nat.mul_le_mul_left/right k h`,
  `Nat.eq_of_mul_eq_mul (hc : 0 < c) : a * c = b * c → a = b`, `Nat.mul_pos`, `Nat.pos_pow` exist.
- Inside `namespace Leemath`, `Nat.foo` may resolve to `Leemath.Nat.foo`; write
  `_root_.Nat.foo` for core ones when ambiguous. `open Ring` opens Lee's `Ring` namespace: write
  `open Leemath.Ring`.
- `omega` needs `import Std.Arith` (comes with NatBasic). It fails on literal products like
  `(0 + 1) * c` or `(0 + 1) * (0 + 1 - 1)` (lee-requests #4): use `decide` or rewrite
  `Nat.zero_add, Nat.one_mul` first. After `induction`/matching, goals show `Nat.zero`,
  `Nat.succ n`: `show` the `0`/`n + 1` form first.
- `rw` rewrites the first match only (with all occurrences of that instance); order matters for
  nested patterns (outer first). `rw` with a lemma whose implicit arguments are not determined
  (e.g. `sumRange_congr (fun k hk => …)`) fails: state it as a `have` with the full type first.
- `linarith`/`nlinarith`/`positivity` work only over `Rat`, `Int`, `Nat` (lee-requests #1);
  over `Int` an equation with `Nat` casts may fail (#6): use `ring` after rewriting.
- No `congr`, no `simp only [..., ↓reduceIte]`-style tricks, no `Nat.strongRecOn`, no `let`
  in tactic blocks (use a `def` or `have` with an explicit value), no `calc`-in-terms; `split` works
  on the goal's first `if` (or `by_cases h : c` then `rw [if_pos h]`/`if_neg`, `dif_pos`/`dif_neg`).
- Instances of classes that extend `Zero`/`One`/`Add`…: give every parent field explicitly
  (`zero := 0`, `add := fun a b => a + b`), and eta-expand proof fields
  (`add_zero := fun a => Int.add_zero' a`); prove `by decide` fields as separate theorems
  (lee-requests #5).
- No `Fin`, `Function.Injective`, `List.Perm` in core (#3): use leemath's.

## When Lee must change

Do not edit `/Users/Shared/ccc/2027/lee`. Add a numbered item to `doc/lee-requests.md` (request,
reproducer `doc/repro/rN_*.lee`, workaround, status) and tell the coordinator.

## More patterns (added while porting the algebra and order layers)

- **`import Minilib.Grind`** maps to `import Leemath.OrderBridge`. `ring` works over any Leemath
  `CommRing` through `CommRing.toStd`. `linarith` proves inequalities over any
  `LinearOrderedField` through `OrderBridge`; see `tests/orderbridge.lee`. It has three gaps
  (lee-requests #19):
  - `=` hypotheses and goals are ignored, so split them into `≤` by hand.
  - The class's own `0`/`1` break it, so first run `rw [← intCast_zero, ← intCast_one] at *`.
  - `nlinarith` does not work there.
- **`ring` with Leemath `0`/`1`** (lee-requests #2): run `rw [← intCast_one]` (or
  `← intCast_zero`) before `ring`. If the goal shows `One.one` after `npow_zero`, use `show … 1 …`.
- **`if` on a classical `Prop`**: `rw [if_pos h]` fails when the condition is a non-beta-reduced
  `(fun x => …) a`. State a helper over a variable predicate instead, such as
  `card_cons_pos (P := fun y => …) l h` in `FiniteGroup.lee`, or the `indic` def in
  `GroupAction.lee`.
- **Quotients**: copy `QuotGroup.lee` / `QuotRing.lee`. Make the quotient a `def` over `Quot`
  (so instance search sees it) and give it a small interface: `proj`, `X.ind`, `proj_sound`,
  `X.lift`, `X.lift_proj`. Prove `proj_eq_iff` with `propext`. Write two-argument lifts as a
  `liftRight` def plus a well-definedness lemma; don't leave `_` proof holes in a `β := …` motive.
- **Instances of `Ring`/`CommRing`** must give `zero`, `one`, `add`, `mul`, `neg` explicitly, for
  example `add := fun x y => x + y`. Give the proof fields as `fun x y => thm x y` (#5). For a
  `Prop` class with instance-implicit parameters, write them on the class:
  `class IsProper {A : Type} [CommRing A] (I : Set A) : Prop`.
- **Pairs**: `match x with | (a, b) => …` in term mode works. Nested `cases … with | mk` on one
  line does not.
- **Counting over finite types**: use `FiniteGroup.card` (classical count), `card_congr`,
  `card_split`, `card_perm`, `card_map`. Use `GroupOrder`'s `card_mem`, `card_eq_count`, `rangeL`,
  `idx`, and `GroupAction`'s `sumOver`, `double_count`, `indic`.
- **Upgrading Lee**: `cargo install lee`, then rerun `doc/repro/*.lee`.
