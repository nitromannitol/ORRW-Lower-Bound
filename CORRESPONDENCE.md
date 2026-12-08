# Correspondence: paper ↔ Lean

Maps every frozen declaration to *Once-reinforced random walk on `ℤ^d` has
range exponent at least `d/(d+1)`* (Ahmed Bou-Rabee and Yuval Peres).

The [paper result map](README.md#which-lean-theorem-proves-which-result) gives
printed result numbers, descriptions, links to both statements, and notes on
differences in formulation; the table below gives the stable labels.

## Conventions

- The paper is pinned at `paper/orrw.tex`; its SHA-256 is in
  `ledger/manifest.yaml`.  Source locations are `orrw.tex:<line range>` plus
  the LaTeX `\label` name. Keep labels as the stable identifiers; the reader
  map adds printed numbers generated from the manuscript.
- The bytes between `-- FROZEN-STATEMENT-BEGIN` and `-- FROZEN-STATEMENT-END`
  are the contract.  A proof attempt may only fill in what follows the end
  marker.  `frozen_sha256` in the manifest pins those bytes.  The recipe is
  exact and worth stating, because a reader who guesses it wrongly concludes
  the pins are broken: take the file's text, start just past the BEGIN marker,
  stop just before the END marker, drop one leading newline if it is there, and
  take the SHA-256 of the UTF-8 encoding of what remains.  Neither marker line
  is included.  `python3 tools/check_manifest.py` is the authority.
- `state` is `SEALED` once the statement is frozen, a proof exists and one check of it has
  been made, and `PROVED` once the proof has also been audited independently (the head of
  `ledger/manifest.yaml` defines the states).  Every node in this development is `PROVED`;
  none is `SEALED`.  `tools/check_axioms.py` fails if the export of any node depends on
  `sorryAx` or on any axiom other than `propext`, `Classical.choice` and `Quot.sound`.

## Modelling rulings

| id | ruling |
|---|---|
| R-001 | The law of the first `n` steps is a probability mass function on the finite set of direction words `Fin n → Dir d`, not a measure on infinite paths.  Every quantity the two main theorems mention is a function of the first `n` steps, so no infinite-horizon measure and no measurability side condition arises.  `ssec:main-results`. |
| R-002 | A site of `ℤ^d` is `Fin d → ℤ` and a step is a `Dir d = Fin d × Bool`; the walk is recorded by its direction word, so the sample space is a `Fintype` and expectations are `Finset` sums. |
| R-003 | `prb` takes a `Prop`-valued predicate and sums `prob w * ite (P w) 1 0` under `Classical`, so that no decidability instance can quietly change which event is being measured. |

### Where a Lean statement is not literally the paper's

The following entries describe the principal modelling conventions.
[VERIFICATION.md](VERIFICATION.md) records the conventions for constants and
each difference in formulation.

| paper | how the Lean statement differs | why |
|---|---|---|
| `lem:exp` | both statements use the ORRW filtration and give bounds at every finite horizon; Lean represents `Φ_{n∧ζ}`, `Γ_{n∧ζ}` and `n∧ζ` as functions of finite histories and assumes the stopped one-step drift | the author's ruling specializes the paper's formulation to finite histories.  Every printed stopping time satisfies the increment identities required in Lean; see F-601 through F-605 |
| `lem:schur` | `LatticeProb.Reff` is the inverse diagonal `-Δ_{A⁺}^{-1}(x,x)`; the effective resistance of the electrical network is a separate definition, `ORRW.Electrical.effResistance`, proved equal to it in `ORRW.Electrical.effResistance_eq_Reff` | ruling L-002 for the library definition; `ORRW.Electrical.one_point_insertion_electrical` states the whole lemma with the electrical resistance.  The other five assertions of the lemma, including both identities of `eq:hbound`, are proved |
| `lem:martingale` | the paper says `(n + Φ_n - Γ_n)` is a supermartingale; the Lean statement is the equivalent one-step drift `1 ≤ E[ΔΓ - ΔΦ]` | that drift is the paper's own `eq:drift`, and it is what the proof of `prop:tail` consumes |

The occupation estimates have separate declarations for the interval bound,
the introductory occupation bound, and the time-averaged corollary.
The last is weaker in its dependence on reinforcement than the display
`eq:cesaro`; see VERIFICATION.md. Proposition `prop:displacement` has separate
finite-horizon and almost-sure declarations. For its untruncated expected exit time,
[`ORRW.lintegral_boxExitTime_le`](ORRW/Support/PathExitTime.lean) passes the uniform
truncated bound to the survival sum on the infinite-path law. The unfrozen
[`ORRW.displacement_and_exit_time`](ORRW/Support/DisplacementLiminf.lean) states
all three clauses of [Proposition 6.1](paper/orrw.tex#L863) with one constant
`C ≥ 1` and a literal extended-real liminf. Its fixed-time expectation uses
the audited finite-history carrier; its liminf uses the infinite-path law and
the maximum over indices `j ≤ n`.

### The infinite-path law

R-001 models the law of the first `n` steps as a pmf on `Fin n -> Dir d`, so it
has no measure on infinite paths of its own.  Two claims in the paper are about
all times at once and so could not be stated under it:

| paper | claim | node |
|---|---|---|
| after `thm:whp` | `liminf |R_n| n^{-d/(d+1)} >= c b^{-d/(d+1)}` a.s. | `ae-range` |
| closing display of `prop:displacement` | `liminf Λ_n n^{-1/(d+1)} >= c b^{-1/(d+1)}` a.s. | `ae-displacement` |

Both are formalized.  `ORRW/Support/InfinitePath.lean` builds
`ORRW.pathMeasure`, the law of the walk on infinite direction words, from the
one-step kernels by the Ionescu-Tulcea theorem; `bridge-path-measure` proves its
finite-dimensional marginals are exactly `ORRW.prob`; and
`ORRW.pathMeasure_event` transfers any fixed-time event across that identity.
The two claims then follow by Borel-Cantelli, as the paper says they do.

`ORRW.path_supermartingale` proves Lemma 3.1 for `n + Φ_n − Γ_n` on this
same path law. `ORRW.pathFiltration_eq_comap_positions` identifies the
filtration at time `n` with the σ-algebra generated by the positions
`X_0, …, X_n`. The proof integrates the finite-word drift after conditioning
on the observed prefix.

`ORRW.path_time_versus_charge` proves the exponential-moment and tail
bounds of Lemma 5.1 on this path law. It uses the position-history
filtration and allows a stopping time that is infinite on some paths.
At each finite horizon the stopped clock is its minimum with the
stopping time. Every finite direction word has positive probability,
so the almost sure bounds on the stopped potential and charge yield
the corresponding finite-word bounds.

[`ORRW.pathSigma_isStoppingTime`](ORRW/Support/PathFirstCrossing.lean)
proves that the first time with `k` crossed edges is a stopping time for the
position filtration. It takes value `⊤` if the path never reaches `k` edges.
[`ORRW.path_insertion_order`](ORRW/Support/PathInsertionOrder.lean) proves
[Lemma 3.2](paper/orrw.tex#L632) for the visited range at a finite crossing,
with both saturation inclusions and the distinct saturated arrival sites.

[`ORRW.pathCharge_succ`](ORRW/Support/PathCharge.lean) gives the recurrence in
[`eq:C-def`](paper/orrw.tex#L588) on the canonical path. The finite-word
bound yields [`ORRW.pathCharge_le_ae`](ORRW/Support/PathCharge.lean), the
[Proposition 3.3](paper/orrw.tex#L669) bound on one almost-sure event for all
times. [`ORRW.pathSigma_tail`](ORRW/Support/PathFirstCrossingTail.lean) proves
[Proposition 5.2](paper/orrw.tex#L792) on that path law with the printed
threshold `8 * C * β * k ^ (1 + 1 / d)`.

`tools/check_coverage.py` confirms that every theorem, lemma and proposition
in the paper is claimed by a node.

### Where each ruling is written down

`R-001`-`R-003` are above.  The rest live beside the definitions they govern, so
that a reader meets the ruling and the object together.  This index exists so
that a cross-reference such as "see ruling L-002" can actually be followed.

| ruling | subject | written in |
|---|---|---|
| `L-001` | `u` is the linear-algebra formula, not a probabilistic expectation | `LatticeProb/Walk/Dirichlet.lean` (library) |
| `L-002` | `Reff` is *defined* by the Schur identity; the electrical content of `eq:schur` is proved in `ORRW/Support/Electrical.lean` | `LatticeProb/Walk/Dirichlet.lean` (library) |
| `L-003` | functions on `A` are extended by zero via `extendZero` | `LatticeProb/Walk/Dirichlet.lean` (library) |
| `L-004` | `Matrix.inv` is junk on a singular matrix; `dirichletLaplacian_isUnit` rules that out | `LatticeProb/Walk/Dirichlet.lean` (library) |
| `R-006` | a `sup` over sites is rendered as a `∀` inside the constant's scope | `ORRW/Frozen/Occupation/OccupationMeasure.lean` |
| `F-***`, `W-***` | per-node transcription decisions | the header of the frozen file that uses them |

The ruling numbers `R-004` and `R-005` are not used.

## Main results

The main results are additionally exposed, stated in full, in
[`ORRW/MainTheorems.lean`](ORRW/MainTheorems.lean), each proved by `exact` of
its certified statement, and all four are restated over a Mathlib-only
vocabulary for the comparator (see [`ORRWAudit/`](ORRWAudit/)).  None takes a cited
result as a hypothesis.

| Source | Main theorem | Certified statement | Comparator |
|---|---|---|---|
| Theorem 1.1, `thm:main` | `ORRW.range_lower_bound` | `ORRW.Frozen.range_lower_bound` | `ORRWAudit/RangeLowerBound/` |
| Theorem 1.2, `thm:whp` | `ORRW.range_tail` | `ORRW.Frozen.range_tail` | `ORRWAudit/RangeTail/` |
| the almost-sure bound after Theorem 1.2 | `ORRW.range_ae` | `ORRW.Frozen.range_ae` | `ORRWAudit/RangeAlmostSure/` |
| Theorem 1.3, `thm:occupation-intro` | `ORRW.occupation_measure` | `ORRW.Frozen.occupation_measure` | `ORRWAudit/OccupationMeasure/` |

## Frozen surface

<!-- FROZEN-SURFACE-BEGIN (generated by tools/sync_docs.py) -->

| id | Lean | paper | state |
|---|---|---|---|
| `thm-main` | [ORRW.Frozen.range_lower_bound](ORRW/Frozen/RangeLowerBound.lean#L22) | [thm:main](paper/orrw.tex#L112) | PROVED |
| `thm-whp` | [ORRW.Frozen.range_tail](ORRW/Frozen/RangeTail.lean#L24) | [thm:whp](paper/orrw.tex#L128) | PROVED |
| `lem-max-exit` | [ORRW.Frozen.max_exit](ORRW/Frozen/Insertion/ExitTimeBounds.lean#L41) | [lem:max-exit](paper/orrw.tex#L423) | PROVED |
| `lem-schur` | [ORRW.Frozen.one_point_insertion](ORRW/Frozen/Insertion/OnePointInsertion.lean#L45) | [lem:schur](paper/orrw.tex#L447) | PROVED |
| `lem-packing` | [ORRW.Frozen.resistance_packing](ORRW/Frozen/Insertion/ResistancePacking.lean#L41) | [lem:packing](paper/orrw.tex#L485) | PROVED |
| `lem-insertion` | [ORRW.Frozen.insertion_inequality](ORRW/Frozen/Insertion/InsertionInequality.lean#L40) | [lem:insertion](paper/orrw.tex#L515) | PROVED |
| `guard-total-weight-pos` | [ORRW.Frozen.totalWeight_pos](ORRW/Frozen/Guards/TotalWeightPos.lean#L18) | model guard for ORRW.stepProb (ORRW/Basic.lean) | PROVED |
| `guard-prob-pmf` | [ORRW.Frozen.sum_prob_eq_one](ORRW/Frozen/Guards/ProbIsPMF.lean#L19) | model guard for ORRW.prob (ORRW/Basic.lean) | PROVED |
| `guard-edges-le-sites` | [ORRW.Frozen.card_edges_le_card_range](ORRW/Frozen/Guards/EdgesLeSites.lean#L22) | [eq:edges-sites](paper/orrw.tex#L723) | PROVED |
| `guard-one-step-witness` | [ORRW.Frozen.expect_card_range_one_step](ORRW/Frozen/Guards/OneStepWitness.lean#L24) | numeric witness for the normalization of ORRW.expect | PROVED |
| `lem-martingale` | [ORRW.Frozen.supermartingale_drift](ORRW/Frozen/Potential/Supermartingale.lean#L55) | [lem:martingale](paper/orrw.tex#L596) | PROVED |
| `lem-walk-order` | [ORRW.Frozen.insertion_order](ORRW/Frozen/Potential/InsertionOrder.lean#L62) | [lem:walk-order](paper/orrw.tex#L632) | PROVED |
| `prop-charge` | [ORRW.Frozen.accumulated_charge](ORRW/Frozen/Potential/AccumulatedCharge.lean#L46) | [prop:charge](paper/orrw.tex#L669) | PROVED |
| `lem-exp` | [ORRW.Frozen.time_versus_charge](ORRW/Frozen/Tail/TimeVersusCharge.lean#L77) | [lem:exp](paper/orrw.tex#L739) | PROVED |
| `prop-tail` | [ORRW.Frozen.sigma_tail](ORRW/Frozen/Tail/SigmaTail.lean#L47) | [prop:tail](paper/orrw.tex#L792) | PROVED |
| `prop-displacement` | [ORRW.Frozen.displacement](ORRW/Frozen/Tail/Displacement.lean#L67) | [prop:displacement](paper/orrw.tex#L863) | PROVED |
| `prop-beta-sharp` | [ORRW.Frozen.exponents_optimal](ORRW/Frozen/Tail/ExponentsOptimal.lean#L47) | [prop:beta-sharp](paper/orrw.tex#L912) | PROVED |
| `lem-green` | [ORRW.Frozen.lazy_green_bounds](ORRW/Frozen/Occupation/LazyGreen.lean#L98) | [lem:green](paper/orrw.tex#L991) | PROVED |
| `thm-occupation` | [ORRW.Frozen.occupation](ORRW/Frozen/Occupation/Occupation.lean#L74) | [thm:return](paper/orrw.tex#L1039) | PROVED |
| `thm-occupation-cesaro` | [ORRW.Frozen.occupation_cesaro](ORRW/Frozen/Occupation/OccupationCesaro.lean#L24) | [eq:cesaro](paper/orrw.tex#L1102) | PROVED |
| `thm-occupation-measure` | [ORRW.Frozen.occupation_measure](ORRW/Frozen/Occupation/OccupationMeasure.lean#L30) | [thm:occupation-intro](paper/orrw.tex#L145) | PROVED |
| `bridge-path-measure` | [ORRW.Frozen.pathMeasure_restr](ORRW/Frozen/AlmostSure/PathMeasureBridge.lean#L38) | not a paper statement; required for the almost-sure corollaries (see CORRESPONDENCE.md, R-001 scope) | PROVED |
| `ae-range` | [ORRW.Frozen.range_ae](ORRW/Frozen/AlmostSure/RangeAlmostSure.lean#L38) | [paper passage](paper/orrw.tex#L138), the Borel-Cantelli corollary stated in prose after thm:whp (ruling A-003) | PROVED |
| `ae-displacement` | [ORRW.Frozen.displacement_ae](ORRW/Frozen/AlmostSure/DisplacementAlmostSure.lean#L32) | [prop:displacement](paper/orrw.tex#L863), almost-sure clause | PROVED |

<!-- FROZEN-SURFACE-END -->

## Why the guards are frozen anchors

The following statements check that the definitions have the intended
normalization and nondegeneracy:

1. `stepProb` divides by `totalWeight`.  Division by zero is `0` in Lean, so a
   vanishing denominator would make `prob ≡ 0` and every expectation bound in
   the development true and worthless.  `guard-total-weight-pos` excludes it,
   and `guard-prob-pmf` is its positive form.
2. `Matrix.inv` is the junk value `0` on a singular matrix, so a mean-exit-time
   defined through it would be identically zero unless the Dirichlet Laplacian
   is proved invertible.
3. `h_A x` is only meaningful for `x ∉ A`; a statement quantified without that
   hypothesis can be true for the wrong reason.

`guard-one-step-witness` pins the normalization against a value computable by
hand: with `d = 2`, one step, the expected range is exactly `2`.
