# Invariant subspaces for hyponormal operators

Daniel Kmita and Carlos Lizama · Lean 4.37.1 · Software 1.1.0 · [Apache-2.0](LICENSE)

This repository contains the Lean proofs of three theorems in the second
version of the paper. The main result is that every bounded hyponormal
operator on an infinite-dimensional complex Hilbert space has a nonzero
proper closed invariant subspace. No separability assumption is required.

| Paper | Lean declaration | What the proof establishes |
| --- | --- | --- |
| Theorem 1.1 | `Review.theorem11` | The invariant subspace theorem stated above, with explicit witnesses for both strict inclusions. |
| Theorem 1.2 | `Review.theorem12` | Under the additional assumption of rational cyclicity or a rank-one self-commutator, two nonzero vectors v and y satisfy ⟨Sv, y⟩ = 0 for every bounded S commuting with T. The closure of the commutant orbit of v is a nontrivial hyperinvariant subspace. |
| Theorem 2.1 | `Review.theorem21` | For a nonscalar hyponormal operator with trace-class self-commutator, the stated growth bound on its perturbation determinant yields the same orthogonality for all S commuting with T. |

The formalization does not assert hyperinvariance for every nonscalar
hyponormal operator. The [concordance](CONCORDANCE.md) maps the paper's
17 numbered results to files and declarations. It explains differences
between the arguments on paper and in Lean.

## Inspect the statements

Read [Challenge.lean](Challenge.lean) first. It imports only Mathlib
modules. Its three intentional `by sorry` terms mark the three statements
to be compared. [Solution.lean](Solution.lean) imports the proof
development independently, defines the same predicates and proves all
three theorems. The modules declare identical names, so do not import both
into one Lean file. The only permitted axioms are `propext`, `Quot.sound`
and `Classical.choice`.

[formalization.yaml](formalization.yaml) describes the hypotheses,
conclusions, source and scope of each theorem. In particular, the Lean
version of Theorem 2.1 allows arbitrary Hilbert space dimension and any
factorization of the form C = DD* as specified there. The correspondence
between the paper and the Lean predicates requires a mathematical reading.

## Reproduce the checks

Use Git, Python 3.9 or later and [elan](https://lean-lang.org/install/).
Begin in the directory containing `lean-toolchain`. Preserve the supplied
`lake-manifest.json`. Fetching the pinned toolchain, dependencies and
Mathlib cache requires internet access.

~~~sh
python3 scripts/check_release.py --submission
lean --version
lake exe cache get
lake build Solution Challenge
lake env lean --stdin < scripts/axioms.lean.in
~~~

The Python check runs offline. It compares the files with the supplied
checksums, the 101 Lean sources with their recorded build digests, the
three statement signatures with their counterparts and the licence
identifiers with the supplied Apache text. It checks the presence of
submission metadata. It does not run Lean, validate the full YAML schema
or authenticate the archive. The build prints three expected warnings for
Challenge. Each of the three proved declarations in Solution should
report exactly the standard axioms listed above.

After the build on a trusted checkout, a separate comparison can be run
with the bundled leanexport and con-ron binaries. Allow at least 1 GiB of
temporary disk space. The script removes the two exports on exit.

~~~sh
bash scripts/compare-exports.sh
~~~

For an integrated Comparator run, use a clean Git checkout on Linux
with bubblewrap installed and permission to create the required namespaces.
The script uses a temporary local configuration for independent checkers
and leaves [comparator.json](comparator.json) unchanged.

~~~sh
bash scripts/verify-comparator.sh > ../comparator-report.json
~~~

Inspect the exit status and the complete JSON report. [Palomar](https://palomar-registry.org/how-to-submit)
runs its own build, checkers and automated review on a public commit.

## Local evidence and limitations

The [local verification records](evidence/README.md) accompany the exact
Lean files in this archive. Lean typechecked each module. Comparator
accepted the exported statements and axiom lists. Its integrated kernel
stage could not start because the local host blocked bubblewrap, so its
overall JSON status is `failure`. In separate runs, Lean, con-ron and
NanoDa accepted the Solution export. A further
[verified con-ron comparison](evidence/con-ron-comparison.log) matched each
of the three Challenge statements to its proved Solution declaration.
These records do not establish Palomar registration or human peer review.

## Manuscript, provenance and citation

Use the theorem numbering of the revised manuscript (version 2).
The [earlier preprint](https://hexagonmath.org/2612.05524v1) provides
historical context. The software version is independent of the paper's
version. The SHA-256 digest of the revised LaTeX file **before adding
public repository and archive links** is

`088fec01d9a94110ce00fa46994d1bf78feb1f0424ac529381bc3ece8998a8c6`

To compare that exact source file, pass its path to
`python3 scripts/check_release.py --submission --manuscript FILE.tex`.
Adding links changes the digest of the TeX file.

The authors selected the problem and directed the investigation.
OpenAI's ChatGPT contributed to the mathematics and manuscript, generated
the formalization and verification scripts, and adapted the earlier
Lean 4.19.0 development to Lean 4.37.1. The details are recorded in
[formalization.yaml](formalization.yaml).

Please cite Daniel Kmita and Carlos Lizama, *Invariant subspaces for
hyponormal operators — Lean formalization*, software version 1.1.0.
Use the version-specific Zenodo DOI when available. Machine-readable
metadata are in [CITATION.cff](CITATION.cff).

This repository is distributed under the
[Apache License, Version 2.0](LICENSE) (SPDX `Apache-2.0`).
The paper and external dependencies retain their separate terms.
