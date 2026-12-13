# Uniformly bounded intersections and the power set in ZF

**Iliya Ravesh** · December 2026 · Preprint for independent review

[Read the paper](paper/MO198950.pdf) · [LaTeX source](paper/MO198950.tex) · [MathOverflow 198950](https://mathoverflow.net/questions/198950) · [Left to Solve](https://lefttosolve.com/p/mo-198950)

For a fixed nonnegative integer $d$, suppose an injection from $\mathcal P(X)$ to itself has images of distinct inputs meeting in at most $d$ points. The manuscript proves in ZF that $X$ has at most $d+1$ points. The identity attains the bound. The original question concerns $d=1$ and infinite $X$.

The proof partitions the points by the membership tests already made. Two early incidences restrict a profile to a finite set of possibilities. The first differing incidence orders any remaining ties. A diagonal construction splits a cell at every stage, in contradiction with Hartogs' theorem.

## Current proof for MathOverflow 198950

[ChoiceFree.lean](ChoiceFree.lean) gives a negative answer for intersection bound one. [PR 267812](https://github.com/lefttosolve2/open-math-agents/pull/267812/files) contains the [statement](https://github.com/iliyaaa7/open-math-agents/blob/344a4bda463ef9800463b6290c6861fd0ec57bee/statements/mo-198950.lean) and [proof](https://github.com/iliyaaa7/open-math-agents/blob/344a4bda463ef9800463b6290c6861fd0ec57bee/proofs/mo-198950.lean). The initial PR description refers to an earlier revision.

The final theorem `Quasi.infiniteFamily` takes excluded middle explicitly, as allowed in ZF. Infinitude means that every finite list misses some point. This definition does not require a sequence of distinct points. The proof constructs the Hartogs bound and all coding operations. The only axioms reported for both the standalone theorem and the submitted `OMA.solution` are `propext` and `Quot.sound`. The local submission checker accepted the proof and its type guard. Official review is pending.

### Why compression works

The new code uses bounded triples instead of arbitrary words. Within a well-ordered set of labels, assign each triple (i,x,y) with x,y at most i the least point still free, in lexicographic order. If no assignment fails, every ordered pair receives at least one output, and distinct pairs have disjoint outputs. Otherwise, at the first failure every point already has a unique earlier triple. All coordinates of these triples are bounded by the failed level i. A finite list covering the segment strictly below i would therefore give a finite list covering the whole set. Recursion on this strictly smaller infinite segment supplies a pairing there. Two distinct flags allow the boundary element i to be encoded along with all smaller entries. This compresses triples and then pairs of triples. Taking a least output in the given label order makes the coding single-valued. No ordering of X itself is used.

[Bridge.lean](Bridge.lean) separately proves equivalence with the initial Lean formulation in ordinary classical Mathlib. It uses `Classical.choice` and is outside the dependency graph of the proof. The result concerns sets and families in Lean. It does not formalize a consistency predicate or a soundness theorem for ZF. The paper treats the general finite bound by a different route.

Run the two files separately in the pinned project after fetching dependencies.

```sh
lake exe cache get Mathlib.Data.Set.Subsingleton Mathlib.Data.List.ProdSigma Mathlib.SetTheory.Cardinal.Arithmetic
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true ChoiceFree.lean
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true Bridge.lean
```

## Earlier word-coding proof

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
