# Stationarity and closed projections on H<sub>ω₂</sub>

[Paper (PDF)](paper/StationarityAndClosedProjections.pdf) · [LaTeX source](paper/StationarityAndClosedProjections.tex) · [Corrected equivalences](Stationarity/Corrected.lean) · [Filter extraction](Stationarity/Capture.lean) · [Unary expansion](Stationarity/Unary.lean)

How many stationarity checks can an existential formula replace? Theorem 4.1 shows that, under a proper class of Woodin cardinals, fewer than ν positive checks cannot certify all entries of a disjoint stationary family of length ν, for ν at most ℵ₁. For a single entry we require co-stationarity.

## Which versions hold?

Section 8 examines [Viale 2022](https://arxiv.org/abs/2109.02285v10) and [Bourbaki 1207](https://arxiv.org/abs/2305.07784v2). In particular, footnote 29 of the first paper distinguishes bounded quantification involving an additional predicate from quantifier-free syntax. The proofs also distinguish two requirements on the generic filter.

| Formulation | Result in the manuscript |
| --- | --- |
| The printed unary signatures | Relative counterexamples in Theorem 4.4 and Proposition 4.5 |
| Theorem 5.6 with bounded ideal predicates and capture as in Theorem 5.5.3(1) | Equivalence in Theorem 8.8 under the standing generic tameness and large cardinal assumptions |
| Theorem 5.6 with bounded predicates and only the filter requirement of Definition 5.5 | Relative counterexample in Proposition 8.9, even with full genericity and precipitousness |
| Theorem 9.12 with bounded predicates in all clauses | Theorem 8.4 equates SSP reflection, companionship, Π₂ consistency, Π₂ forceability and closed projections. Corollary 8.7 gives the dense-code star formulation. |

Capture means that the generic extension of the base contains every ambient subset of ω₁. A countably closed collapse can preserve the Chang model and a generic filter over the same base, while making CH true. That separates the filter-only requirement from capture.

Theorem 8.4 uses a proper class of Woodin cardinals and a supercompact. It applies to all universally Baire predicates by working locally with one finite join D in L(D,ℝ). The proof transports a second predicate coding the forcing definition by applying Woodin's comparison to their tagged pair. This avoids global Sealing. The theorem treats both bounded ideal formulas and bounded formulas allowing the real predicates as well. It uses the chosen language in the bounded forcing axiom too. The mixed version with only unary reflection is a separate question.

## The unary counterexample

Take a countable family F of pairwise disjoint stationary subsets of ω₁. In the first-order language with pure bounded relations, Gödel operations, a unary ideal predicate and predicates on real tuples, consider

$$
\operatorname{Bad}(F) \equiv \exists y\,(y\in F\land\mathrm{NS}_{\omega_1}(y)).
$$

This fails in the ground structure. Corollary 4.3 constructs an embedding into an ultrapower where it holds of the image of F. Every individually mapped member stays stationary. The new witness lies outside the pointwise image of the family.

* **Theorem 4.1 and Lemma 4.2** give proofs by generic iterations and by restricting the club filter. A fixed auxiliary stationary set can lose stationarity on deleting at most one of the disjoint pieces.
* **Theorem 4.4** gives relative counterexamples to the model companion implications of [Viale, Theorem 5.6](https://arxiv.org/abs/2109.02285v10) and [Viale, Theorem 9.12](https://arxiv.org/abs/2305.07784v2). The constructions specify the generic tameness and Sealing assumptions separately.
* **Proposition 4.5** gives a Π₂ sentence separating the consistency clause of Theorem 9.12 from truth in the structure. The sentence fails in every set-forcing extension as well.
* **Appendix C** gives a direct check in the MM⁺⁺ worlds and describes the formalization.

The negative results of Section 4 concern the printed first-order signatures. Naming all bounded formulas containing the ideal predicate permits simultaneous tests and blocks this embedding. The paper also studies that stronger language and its relation to closed projections. The counterexample does not refute the forcing theorem of Asperó and Schindler.

## Lean verification

Use Lean and Mathlib v4.19.0. In a checkout with the matching toolchain, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

| File | Checked content |
| --- | --- |
| [Cuts.lean](Stationarity/Cuts.lean) | Arbitrary filter, exceptional sets, width, separation under test reflection, finite and countable avoidance |
| [Diagram.lean](Stationarity/Diagram.lean) | Small supports, diagonal embedding, first-order syntax and semantics of Bad |
| [Obstruction.lean](Stationarity/Obstruction.lean) | Finite diagrams, an embedding into an ultrapower, failure of model completeness |
| [Transfer.lean](Stationarity/Transfer.lean) | Coding finite signed diagrams by first-order formulas and deriving realization from universal transfer |
| [Unary.lean](Stationarity/Unary.lean) | Actual signature expansion by one unary relation and failure of existential closure and model completeness |
| [Stationarity.lean](Stationarity.lean) | Finite and countable support corollaries |
| [Maximality.lean](Stationarity/Maximality.lean) | Existential complements, elimination and Π₂ consistency |
| [Comparison.lean](Stationarity/Comparison.lean) | Embedding into an ultrapower of another structure, reflection from model completeness |
| [Corrected.lean](Stationarity/Corrected.lean) | Logical comparison of the four clauses and the forcing-code reading argument |
| [Capture.lean](Stationarity/Capture.lean) | Ground generic filter, directedness, dense requirements, marks and coding from reflection of individual events |
| [Boundary.lean](Stationarity/Boundary.lean) | Failure of the unary witness with a family predicate and the missing-real obstruction |

The positive results use Mathlib first-order syntax. `Maximality.corrected912` takes existential agreement through a class of worlds, an embedding into a distinguished world and existential complements in that world. It proves the reflection, model-completeness, consistency and forceability equivalences. `Maximality.corrected56_filter` derives the generic filter from individual existential comparisons. The interpretation of the tests, the extension filter, the transfer of the forcing definitions, and recovery of coded sets inside the extension are paper inputs. These are conditional formalizations.

The main unary theorem is `Stationarity.Unary.counterexample`. It assumes a coded disjoint positive family and preservation of ground universal sentences by the structures restricted to positive sets. The transfer file also derives the needed finite realization from a club extension with universal transfer. The Lean proofs are generic in the underlying filter and structure. The application to the club filter on ω₁, the forcing and iterability inputs, the positive sides of the two relative counterexamples and Proposition 4.5 are proved or sourced in the paper. The formalization does not construct a model of the large cardinal hypotheses.

## Typesetting

Run the following from the repository root with a LaTeX installation providing AMS classes, Latin Modern and microtype.

```sh
cd paper
pdflatex -halt-on-error StationarityAndClosedProjections.tex
pdflatex -halt-on-error StationarityAndClosedProjections.tex
pdflatex -halt-on-error StationarityAndClosedProjections.tex
```
