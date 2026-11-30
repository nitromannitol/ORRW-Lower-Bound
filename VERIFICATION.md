# Paper and Lean correspondence

This note applies to the manuscript snapshot recorded in
[paper/README.md](paper/README.md). The [result map](README.md#which-lean-theorem-proves-which-result)
links all 16 theorem, lemma, and proposition environments to their Lean
statements. There are 24 frozen declarations, including supporting statements
about the probability law and separate almost-sure conclusions.

The Lean kernel checks the formal statements and their proofs. Matching those
statements to the paper requires mathematical review. Hashes and source-label
checks detect changes; they do not perform that review.

## Constants

The paper now uses `C ≥ 1` and `C⁻¹` where the frozen statements sometimes use
separate `c > 0`, `C > 0`, or `K > 0`. These are dimension-dependent existence
claims. Taking the paper's constant at least `max(1, C, K, 1/c)` gives its upper
and lower bounds. In a tail estimate, increasing the time threshold or decreasing
the range threshold shrinks the event, while replacing `c` by a smaller positive
constant weakens the exponential upper bound. Thus the common-constant convention
does not require changing the frozen statements. A maximum also combines the
constants for expectation and almost-sure bounds in Proposition 6.1.

Lemma 8.1 is different: its explicit gradient constant is part of the statement.
Both paper and Lean give `4 d^(3/2) sqrt(R)` for the sum over undirected edges.
Lean indexes each such edge once by a site and a positive coordinate direction.

## Differences in formulation

- **Finite and infinite paths.** Fixed-time expectations and probabilities use
  finite direction histories. `pathMeasure_restr` identifies these laws with
  the marginals of the infinite-path measure. The almost-sure range and
  displacement theorems use that measure and prove eventual lower bounds,
  which imply the paper's liminf bounds.
- **Exit times.** The displacement theorem bounds every finite partial sum of
  exit-time tail probabilities in the older frozen finite-horizon statement.
  The proved provider `ORRW.lintegral_boxExitTime_le` bounds the untruncated
  expected exit time under the infinite-path law. The combined theorem
  `ORRW.displacement_and_exit_time` uses this bound and states the literal
  displacement liminf in the extended reals with the same constant.
- **Exit-time normalization.** The paper and Lean define `u_A = -Δ_A⁻¹ 1`.
  For the discrete-time simple random walk of the paper, `2d u_A(x)` is the
  expected exit time. The header of the library module
  `LatticeProb/Walk/Dirichlet.lean` describes the continuous-time walk with rate one
  along each edge, for which `u_A` itself is the expected exit time. The algebraic
  definition is the same in both readings; the probabilistic interpretation is not
  a separate frozen theorem.
- **Effective resistance.** `LatticeProb.Reff` is defined by the inverse diagonal of
  the Dirichlet Laplacian, and the algebraic identities and bounds of Lemma 2.2
  are proved for that definition. The electrical reading is proved in
  `ORRW/Support/Electrical.lean`: `ORRW.Electrical.effResistance A x` is the
  voltage drop of the unit voltage (harmonic on `A`, equal to `1` at `x` and to
  `0` off `A⁺`) divided by the current it sends out of `x`, the unit voltage
  exists and is unique, `effResistance_eq_Reff` identifies it with
  `-Δ_{A⁺}^{-1}(x,x)`, and the Dirichlet principle
  `one_div_reff_le_edgeEnergy` shows that `1 / Reff` is the least energy of a
  voltage equal to `1` at `x` and `0` off `A⁺`.
  `one_point_insertion_electrical` restates Lemma 2.2 with this resistance.
- **Supermartingales.** Lemma 3.1 is expressed as the one-step conditional drift
  inequality on each finite history. Lemma 5.1 uses finite-history processes
  and a clock with predictable increments in `{0,1}`. Stopped adapted processes
  and the clock `n ∧ ζ` satisfy these conditions. The correspondence with the
  paper's stochastic-process formulation is explained in the source headers.
- **Uniformity in a site.** A bound for the supremum over sites is represented
  by a universal quantifier over sites inside the constant's scope.
- **Occupation corollary.** The paper's `eq:cesaro` bounds the sum of return
  probabilities by `C (1 + (β−1)^(d/(d+1))) n^(1/(d+1))`.
  The frozen `occupation_cesaro` instead bounds their average by
  `C β n^(−d/(d+1))`. It is a weaker consequence, not the literal
  display. The dimension-specific interval estimate in `occupation` retains
  the sharper `(β−1)` dependence and implies the display by the
  elementary simplification given in the paper; that corollary is
  `ORRW.occupation_cesaro_sharp` in `ORRW/Support/CesaroSharp.lean`.

## Reproducing the checks

Run `python3 tools/verify.py`. The generated [certificate](CERTIFICATE.md)
records the source hash, frozen statement hashes, toolchain, and axiom audit.
Only `propext`, `Classical.choice`, and `Quot.sound` are permitted. The checker
rejects failed Lean commands, missing exports, and unexpected axioms, including
`sorryAx`.

The manifest's `SEALED` status records a successful check; it does not assert
an independent mathematical audit. The clause, exponent, and constant scans
are review aids, and their recorded exceptions must be read with the statements.
The formalization does not cover the literature survey, simulations, figures,
or open questions.
