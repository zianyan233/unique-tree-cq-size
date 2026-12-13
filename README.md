# Double-exponential size of unique fitting tree queries

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25143285.svg)](https://doi.org/10.5281/zenodo.25143285)

**Yuanhongde Wang** · [Preprint](paper/main.pdf) · [Lean proof](lean/UniqueTree.lean) · [Scope and checks](AUDIT.md)

A sample can specify exactly one fitting tree conjunctive query up to equivalence, yet every explicit tree query representing the answer can be doubly exponentially large.

For every nonnegative integer `k`, the fixed schema has four unary and two binary symbols. There are at most `14 k² + 36 k + 47` positive facts and a fixed family of negatives. Every fitting tree query requires at least **2^L binary atoms**, where **L = 4(2^(k+1) − 1)**. The positives alone have a most-specific fit with the same lower bound for every representative.

The new scope is **unique, most-specific and strongly most-general fits, and the explicit size of each basis member**. The proof of Theorem 5.37 on p. 56 of the extended version already identifies a weakly most-general witness for its own lower bound. No priority is claimed for that case.

This addresses the remaining explicit-size question following [PODS 2023, Theorem 5.21](https://doi.org/10.1145/3584372.3588655) and [the extended version, Theorem 5.37](https://arxiv.org/pdf/2206.05080v3#page=56). It concerns explicit unshared trees, not the number of equivalence classes or the size of a compressed representation. The article identifying the question is by ten Cate, Dalmau, Funk and Lutz. The result in this repository is a separate preprint.

## Construction

A product of small bit automata has a single long connected path at its distinguished point, with no unintended edges in either direction. A three-state factor gives two ordinary tags and a third state carrying both. The explicit query branches at every level. Private copies of the path absorb all backward traversals. A fixed negative template forces the extra paths as well as the branching. Finally, deleting the marks at one addressed terminal state distinguishes each of the exponentially many leaf addresses.

## Reproduce

Use Python 3.10 or later, Lean 4.33.1 and the matching Mathlib release. No solver or third-party Python package is needed.

```sh
sha256sum -c SHA256SUMS
python3 verification/check.py > observed.txt
diff -u verification/expected.txt observed.txt
lake update
lake exe cache get
lake env lean -j1 -DwarningAsError=true lean/UniqueTree.lean > observed-axioms.txt
diff -u verification/axioms.txt observed-axioms.txt
```

The standalone proof checks all parameters. Its 74 theorem reports have no dependencies beyond `propext`, `Classical.choice`, and `Quot.sound`. The two endpoint theorems are `ClockTree.double_exp` and `ClockTree.positives_only`. The exact tests are finite cross-checks, not evidence substituted for the general proof.

To rebuild the typeset manuscript run `pdflatex main.tex` twice in `paper/`. The source and verification materials are available under the [MIT license](LICENSE).
