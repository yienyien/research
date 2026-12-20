# Formalisation of the finiteness theorem (Lean 4)

Machine-checked companion to the result on the edit distance between two
non-recursive JSON schemas: the distance from `R` to `T` is finite if and only
if condition (C) holds. The paper proof, in French, is
[`notes/preuve-finitude.md`](../notes/preuve-finitude.md); its section 8 maps
each step to the Lean lemmas and lists where the two formulations differ.

## Status

**The theorem is proved**: the project compiles without any `sorry`, and
`#print axioms Finitude.finitude` reports only the standard axioms `propext`,
`Quot.sound` and `Classical.choice`.

```lean
theorem finitude {R T : Ty} (hR : R.WF) (hT : T.WF) : FiniteDist R T ↔ CondC R T
```

| Part | File |
|---|---|
| JSON values with holes, the five edit operations, operation sequences | `Basic.lean`, `Within.lean` |
| Relations between holes (occurrence, kind and order of the lowest common ancestor) | `Lca.lean` |
| **Common-container lemma** (`Steps.occ`, `Steps.lca`) | `Container.lean` |
| Substitution of holes; operation sequences survive it (`Steps.bind`) | `Subst.lean` |
| Schemas of the fragment, membership, finiteness of the distance | `Schema.lean` |
| Skeletons, receivers, condition (C) | `Statement.lean` |
| Finite shapes (`Sh`), realisation (`Rep`), normal forms (`Nrm`) | `Shape.lean` |
| Shapes and values agree on holes and relations; rekeying | `Realize.lean` |
| Normalisation of a finite value | `Norm.lean` |
| Uniqueness of the normal form | `Uniq.lean` |
| **Transport lemma** (`transport`) | `Transport.lean` |
| Scalar erasure | `Skeleton.lean` |
| Every document of `R` is a filled skeleton | `Cover.lean` |
| Skeletons are finite and finitely many up to scalars | `Enum.lean` |
| Receivers are finite; filling versus substitution | `Receiver.lean` |
| **Sufficiency** (`sufficiency`) | `Sufficiency.lean` |
| Definitions for necessity (element holes, plugging, siblings, sub-schemas) | `NecDefs.lean` |
| Holes and relations after substitution | `BindRel.lean` |
| Lifting a document sequence to a context sequence | `LiftPlug.lean` |
| Few neighbour pairs are separated; long runs of siblings | `Siblings.lean` |
| Bounds, witnesses, repeated blocks, soundness of skeletons | `Witness.lean` |
| From the final document to a receiver | `RecvWindows.lean` |
| **Necessity** (`necessity`) | `Necessity.lean` |
| **Theorem** (`finitude`) | `Main.lean` |
| Concrete checks, including `no_merge` | `Examples.lean` |
| Two concrete consequences: `wrap_finite`, `merge_infinite` | `Corollaries.lean` |

What Lean guarantees is the theorem as stated with these definitions. Whether
the definitions say what is intended has to be checked by reading them (see the
reading guide). The formal condition `CondC` is a reformulation, with holes, of
condition (C) of the paper proof. Their equivalence is not proved directly; it
follows from the two theorems, which characterise the same property, provided
the paper proof is right.

### How sufficiency is assembled

1. `Mem.cover`: a document `u` of `R` is `bind (asArr τ) S` for a skeleton `S`.
2. `Skel.enum`: `S` has a finite shape `s` without repeated hole, and its
   scalar-erased shape lies in a finite list `L`.
3. For each erased shape, condition (C) gives a receiver `V`; `Recv.finite`
   gives it a shape; `transport` gives a bound that depends on `S` only through
   the size of `s`.
4. `Steps.bind` carries the sequence from `S` to `V` over to the filled
   documents; `Rep.fill_bind` flattens the inserted arrays; `Recv` gives
   membership in `T`.
5. The bound is the maximum over the finite list `L`.

`transport` itself: normalise both values (`Rep.norm`), identify the normal
forms (`Nrm.uniq`), move between two realisations of the same shape by renaming
keys (`Rep.rekey`).

### How necessity is assembled

1. Fill each hole of the skeleton with a long repetition of a block of
   witnesses (`witnesses`, `rep`, `Skel.sound`); the hypothesis gives a document
   of `T` at bounded distance.
2. View every element of these arrays as a hole and lift the operation sequence
   to contexts after plugging at most one hole per operation
   (`Steps.lift_plug`).
3. At most `2 * n` neighbour pairs are separated (`sib_run`); a pigeonhole
   argument gives, for each hole, a long window of elements that are still
   elements of one same array (`clean_window`, `sibs_window`).
4. Put a hole back in place of the first element of each window: the result is
   a receiver (`recv_of_windows`), of the same shape as the skeleton
   (`Lca.bind_iff`, `Steps.lca`).

## Build

```
cd formal
lake build
```

Requires Lean 4 (the version is pinned in `lean-toolchain`); no external
library. Object keys are natural numbers standing for key names.

## Reading guide

To check that the formal statement says what is intended, read, in order:
`Basic.lean` (values, `Op`, `Step`, `Steps`, `Within`), `Schema.lean`
(`Ty`, `Mem`, `FiniteDist`), `Lca.lean` (`Occ`, `Lca`), and `Statement.lean`
(`fill`, `Skel`, `Recv`, `SameShape`, `CondC`, `finitude`). The comments in the
Lean sources are in English; the paper proof they cite is in French.

## License

© 2026 Aurélien Moreau. Licensed under the Apache License, Version 2.0: see
[`LICENSE-APACHE`](../LICENSE-APACHE) and [`NOTICE`](NOTICE).
