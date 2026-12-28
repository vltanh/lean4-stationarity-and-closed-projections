# Stationarity and closed projections on H<sub>ω₂</sub>

[Paper (PDF)](paper/StationarityAndClosedProjections.pdf) · [LaTeX source](paper/StationarityAndClosedProjections.tex) · [Lean theorems](Stationarity.lean) · [Unary expansion](Stationarity/Unary.lean)

How many stationarity checks can an existential formula replace? Theorem 4.1 shows that, under a proper class of Woodin cardinals, fewer than ν positive checks cannot certify all entries of a disjoint stationary family of length ν, for ν at most ℵ₁. For a single entry we require co-stationarity.

## Counterexample

Take a countable family F of pairwise disjoint stationary subsets of ω₁. In the first-order language with pure bounded relations, Gödel operations, a unary ideal predicate and predicates on real tuples, consider

$$
\operatorname{Bad}(F) \equiv \exists y\,(y\in F\land\mathrm{NS}_{\omega_1}(y)).
$$

This fails in the ground structure. Corollary 4.3 constructs an embedding into an ultrapower where it holds of the image of F. Every individually mapped member stays stationary. The new witness lies outside the pointwise image of the family.

* **Theorem 4.1 and Lemma 4.2** give proofs by generic iterations and by restricting the club filter. A fixed auxiliary stationary set can lose stationarity on deleting at most one of the disjoint pieces.
* **Theorem 4.4** gives relative counterexamples to the model companion implications of [Viale, Theorem 5.6](https://arxiv.org/abs/2109.02285v10) and [Viale, Theorem 9.12](https://arxiv.org/abs/2305.07784v2). The constructions specify the generic tameness and Sealing assumptions separately.
* **Proposition 4.5** gives a Π₂ sentence separating the consistency clause of Theorem 9.12 from truth in the structure. The sentence fails in every set-forcing extension as well.
* **Appendix C** gives a direct check in the MM⁺⁺ worlds and describes the formalization.

These claims concern the printed first-order signatures. Naming all bounded formulas containing the ideal predicate permits simultaneous tests and blocks this embedding. The paper also studies that stronger language and its relation to closed projections. The counterexample does not refute the forcing theorem of Asperó and Schindler.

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

The main unary theorem is `Stationarity.Unary.counterexample`. It assumes a coded disjoint positive family and preservation of ground universal sentences by the structures restricted to positive sets. The transfer file also derives the needed finite realization from a club extension with universal transfer. The Lean proofs are generic in the underlying filter and structure. The application to the club filter on ω₁, the forcing and iterability inputs, the positive sides of the two relative counterexamples and Proposition 4.5 are proved or sourced in the paper. The formalization does not construct a model of the large cardinal hypotheses.

## Typesetting

Run the following from the repository root with a LaTeX installation providing AMS classes, Latin Modern and microtype.

```sh
cd paper
pdflatex -halt-on-error StationarityAndClosedProjections.tex
pdflatex -halt-on-error StationarityAndClosedProjections.tex
pdflatex -halt-on-error StationarityAndClosedProjections.tex
```
