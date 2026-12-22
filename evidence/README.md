# Local checks for software 1.1.0

## Scope

The source revision is the one enumerated in [build.tsv](build.tsv). The
compiler was Lean 4.37.1 for Linux x86-64, commit
`6be762c4573d467cf3159beda61a8e74cc269a36`. The build used the matching
Mathlib cache and the library paths for the pinned revisions in
`lake-manifest.json`. Each mathematical module was typechecked with Lean
during the port, in dependency order as prerequisites became available.
The root module, Challenge and Solution were compiled separately. This
was an incremental local build. Palomar performs its own clean build.

The final diagnostics were empty for all 98 mathematical files, the
aggregate import and Solution. The three warnings in Challenge are for
its three intentionally open theorem statements. Neither Solution nor
any of its local dependencies imports Challenge. A source search and
the axiom inspection of the three proved declarations found no admitted
proof or additional axiom in those results.

## Relation to the manuscript

The source texts whose digests appear in `build.tsv` are unchanged in
this distribution. These checks were run during the Lean 4.37.1 port,
before the latest editorial revisions to the manuscript and updates to
the licence, citation and packaging files. The revised manuscript uses
the same three mathematical statements. The source identifier in
[formalization.yaml](../formalization.yaml) covers the revised LaTeX
before adding public links.

The formalization adapts the authors' earlier private Lean 4.19.0
development. The three theorem signatures were compared as text with
the earlier proof file. The predicates are unchanged except for an
explicit coercion to the underlying linear map in the rank hypothesis
of Theorem 1.2. The [concordance](../CONCORDANCE.md) describes how to
inspect the current proof sources.

## Checks on Solution

The output in [axioms.log](axioms.log) comes from the commands in
`scripts/axioms.lean.in`. The three entries were inspected in a fresh Lean
process importing Solution only. The dependency sets are exactly
`propext`, `Classical.choice` and `Quot.sound`.

Lean exported the three targets and their dependencies separately from
Challenge and Solution with lean4export 3.1.0. For this diagnostic the
exported files were supplied to the Comparator bundled with Lean 4.37.1.
The large intermediate exports and compiled files are omitted.

## Comparator result and limits

For the final sources, both `compare_statements` and `check_axioms`
returned `success`. The [unedited JSON](comparator-exports.json) reports
an overall `failure`. The local runner could not create the network
namespace required by bubblewrap for the integrated kernel stage. That
stage stopped before launching the checker. The exported inputs were
provided directly, so the dependency, build and export phases show up
as skipped in this report. The result is a partial diagnostic. A clean,
sandboxed run on a compatible Linux host and Palomar's own review remain
separate checks.

The comparison of Challenge and Solution used the three theorem names
listed in comparator.json. During preparation we aligned the Mathlib imports
to select the same complex normed-ring instance for both definitions of
`Review.J`. The final Challenge imports only Mathlib. The statement text
and the Solution proof terms did not require a change for this adjustment.

| Local export | Size in bytes | SHA-256 |
| --- | ---: | --- |
| Challenge | 121603808 | `737a967a24288a7f4f2b6dba41c496ea7dfe9ddea7c0f93fe5a4b6074b7dd863` |
| Solution | 530050391 | `c1733c9f70a54ef71bf8b8766245f127ad687febdccda6d5f219339bc55476eb` |

The export digests identify the exact local inputs. Ordering may vary
between runs. Reproducing the theorem and axiom checks is the relevant
test for a new build.

## Separate checker runs

The default Lean kernel accepted the Solution export using
`leanchecker --silent --from-export Solution.ndjson`. The separate con-ron
run accepted all 66,317 declarations in that export, including the
transitive dependencies used by the targets.

A second run used con-ron in verified comparison mode on **both** files.

~~~sh
con-ron --verified --jobs=3 --progress=20s --compare Challenge.ndjson Solution.ndjson
~~~

The command exited successfully. It accepted 66,317 Solution declarations
and 23,085 Challenge declarations, and individually justified the three
open statements from the proved theorems. See the original
[comparison log](con-ron-comparison.log). The declaration counts include
the imported library dependencies.

The NanoDa binary bundled with Lean 4.37.1 also accepted Solution.ndjson
in a separate single-threaded run with the natural-number and string
extensions enabled. The separate runs used the same Solution export.
The [runner transcript](standalone-kernels.txt) prints an acceptance line
after each successful command. The script exited with status 0.
The permitted list of three axioms was independently checked by Comparator
and by the Lean axiom inspection. The checker runs reported here are
local software checks. They do not indicate an official Palomar result.
