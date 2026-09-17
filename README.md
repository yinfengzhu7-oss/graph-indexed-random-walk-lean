# Graph-indexed random walks in Lean 4

A Lean 4 + mathlib formalization of the BHM expectation inequality, the LNR expectation inequality, and strictness of LNR for graphs containing a cycle, as stated in the [included manuscript (PDF)](paper/GraphIndexedRandomWalk.pdf).

| Result | Specification | Proof |
| --- | --- | --- |
| BHM, Theorem 1.1 | `GIRW.BHMExpectationStatement` | `GIRW.bhm_verified` |
| LNR, Corollary 1.2 | `GIRW.LNRExpectationStatement` | `GIRW.lnr_verified` |
| LNR strictness for cyclic graphs | `GIRW.LNRStrictStatement` | `GIRW.lnr_strict_verified` |

The final proofs are in [GIRW/Main.lean](GIRW/Main.lean). The specifications and graph model are in [GIRW/GraphModel.lean](GIRW/GraphModel.lean). Height functions are integer-valued; standard edge differences have absolute value 1, and lazy edge differences have absolute value at most 1. Expectations are uniform means over the actual finite spaces of height functions rooted at zero, with range defined as maximum minus minimum.

## Reproduce

Install Git and [Lean via elan](https://lean-lang.org/install/manual/), then run these commands from this repository's root directory:

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

`lean-toolchain` selects Lean **4.34.0**. mathlib is pinned to commit **5ed2965256430c3649e86755f9576b54eca72435** (tag `v4.34.0`); all other dependency revisions are recorded in `lake-manifest.json`. Keep the committed manifest to reproduce these versions.

For a build, axiom audit, dependency-revision check, and source-hash report in one command, install Python 3.9 or later and run:

```sh
python verify.py
```

On systems where Python is named `python3`, use `python3 verify.py`. The script uses `lake` on PATH; an explicit executable can be supplied with `--lake`. It writes results to `verification/verification.json` and `verification/axioms.log`. When the manuscript PDF is present, the script also checks its hash against the verified version. The PDF is not needed to compile or audit any theorem.

## Verification scope

[Audit.lean](Audit.lean) checks the transitive axiom dependencies of every `GIRW` definition and theorem, including generated auxiliary declarations. It allows only Lean's standard foundational axioms `propext`, `Classical.choice`, and `Quot.sound`, and checks that all three final proof terms have their exact target types. The proof sources contain no `sorry`, `admit`, new axioms, or `native_decide`.

There are 51 proof modules and 697 explicitly written theorem/lemma declarations, including auxiliary results. [FORMAL_COVERAGE_REVIEW.md](FORMAL_COVERAGE_REVIEW.md) maps the manuscript's proof chain to these modules. Several steps use equivalent proofs: Gram/autocorrelation and Cauchy–Schwarz for the boundary comparison, a smooth arcsin substitution for integral bounds, cut-vertex induction for general lazy rank surplus, and binomial/cosine identities for path balancing. This formalizes the mathematical proof chain; it is not a literal transcription of every sentence or a verification of historical attribution.

## Provenance

The formalization was developed independently from the supplied 16-page manuscript and general mathlib dependencies. No other materials in the original research repository were used. The manuscript is included at [paper/GraphIndexedRandomWalk.pdf](paper/GraphIndexedRandomWalk.pdf). This copy is byte-for-byte identical to the version used for the formalization; its SHA-256 is:

```text
02f66497dfd9e0510d542dc5605020a96652b8ffcb5e64214d436f3fc46a01e1
```

[provenance.json](provenance.json) records the hashes of the unchanged proof sources copied from the original verified project. The release replaces machine-specific dependency paths and launch scripts with Git-pinned dependencies and a portable verifier. The release's own build and audit evidence is in [verification/verification.json](verification/verification.json); rerunning `verify.py` regenerates it for your checkout.
