# Uniformly bounded intersections and the power set in ZF

**Iliya Ravesh** · December 2026 · Preprint for independent review

[Read the paper](paper/MO198950.pdf) · [LaTeX source](paper/MO198950.tex) · [MathOverflow 198950](https://mathoverflow.net/questions/198950) · [Left to Solve](https://lefttosolve.com/p/mo-198950)

For a fixed nonnegative integer $d$, suppose an injection from $\mathcal P(X)$ to itself has images of distinct inputs meeting in at most $d$ points. The manuscript proves in ZF that $X$ has at most $d+1$ points. The identity attains the bound. The original question concerns $d=1$ and infinite $X$.

The proof partitions the points by the membership tests already made. Two early incidences restrict a profile to a finite set of possibilities. The first differing incidence orders any remaining ties. A diagonal construction splits a cell at every stage, in contradiction with Hartogs' theorem.

## Revised proof of the original question

[Revised.lean](Revised.lean) is a self-contained alternative for the case $d=1$. Run `lake env lean -DwarningAsError=true Revised.lean` using the pinned environment. Compile it separately from the original modules, which share declaration names.

* `Quasi.noFamilyZF` assumes excluded middle and three distinct points. It constructs the Hartogs bound, truncation, uniform coding and escape internally.
* `Quasi.infiniteResult` assumes excluded middle and decidable equality on the infinite type. Both reports list only `propext` and `Quot.sound`.
* The closed Lean adapter uses the standard classical instances and reports `Classical.choice`. The formalization is at the object level. The mathematical argument can be read in classical ZF. No formal relative consistency claim or priority claim is made.

The word coding proof in this revision replaces the appeal to constructibility for pairs. The manuscript and original files below describe the earlier route.

## Original Lean files

Both files concern the original bound $d=1$.

| Declaration | Scope | Axiom report |
| --- | --- | --- |
| [Quasi.diagonal](Core198950.lean) | Diagonal escape given an injection of small codes | None |
| [Quasi.obstruction](Core198950.lean) | The recursion, with excluded middle, an index order and bound, truncation and uniform coding supplied explicitly | propext, Quot.sound |
| [Quasi.noEquinumerousFamily](MO198950.lean) | Closed theorem for infinite types in ordinary Lean | propext, Classical.choice, Quot.sound |

The ZF interpretation is important. For the core theorem take the Hartogs ordinal of the power set as the index. On this ordinal and on subsets of the well-ordered tag space, truncate to the first two elements. The finite escape operation uses the least missing binary code. On infinite suborders, transfer the constructible pairing of Section 2 through the unique order isomorphism to the order type and use the diagonal lemma. These uniform constructions are justified in the paper. The separate Lean instantiation uses the ambient well-ordering theorem. It cannot by itself establish a result about consistency relative to ZF. The manuscript contains the proof for arbitrary finite bounds. No priority or acceptance is claimed.

## Reproduce

Lean 4.33.1 and Mathlib are pinned in the project files. With Elan installed, run from the repository root

```sh
lake update
lake exe cache get Mathlib.SetTheory.Cardinal.Arithmetic
lake build MO198950
lake env lean -DwarningAsError=true Core198950.lean
lake env lean -DwarningAsError=true MO198950.lean
```

OpenAI Codex developed the argument, drafted the paper and wrote the Lean code at the author's request. The preprint awaits independent mathematical review.
