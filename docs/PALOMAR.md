# Palomar preparation and scope

This repository supplies a Challenge/Solution package whose three selected
graph/arithmetic claims passed the configured mechanical checks. Palomar
registration and external editorial approval are not claimed.

## Selected formal claims

The graph target is the unrestricted two-graph inequality in
[the proof manuscript](PROOF.md), Section 3: for every finite vertex set and
every pair of graphs (D,E), with (D) containing no (K_4) and (E) no
(K_5),

\[
|D|+|E|+|D\cap E|
\leq \max_{m_1+m_2+m_3+m_4=n}
\left(3\sum_{i<j}m_im_j-2m_1m_2\right),
\qquad m_i\in\mathbb N.
\]

The package also selects the exact arithmetic evaluation of this maximum
and a statement that the formula is the greatest combined edge score over
actual graph pairs on `Fin n`. The latter includes an attaining pair for
every natural `n`, obtained from the four-cluster integer construction.
At commit `b50eefd60a34be748949fa3859489d24e291c538`,
[workflow run 48439806128](https://github.com/vltanh/lean4-lollipop/actions/runs/48439806128)
passed complete compilation, the axiom audit of 416 declarations under
`Lollipop`, and Comparator with `--paranoid` for all three selected theorem
names. Lean default, Lean paranoid, Lean4Lean, NanoDa, con-leche, and con-ron
accepted the exported solution. The [verification record](VERIFICATION.md)
records the exact scope and results.

These are graph and arithmetic statements with a geometric application. A formal proof of them
does not by itself formalize the theorem about connected components of the
complement of arbitrary Euclidean lollipops. That theorem also needs formal
proofs of the complete geometric pair-crossing bound,
the generic-position reduction, the region-count identity, and
geometric attainment by arbitrarily many copies. Those bridges are arguments
in the manuscript and must not be silently treated as Lean theorems or custom
axioms.

The repository also contains compiled proofs for the actual four-stem and
five-circle obstruction graphs and their graph-score bound. These modules
were included in the same successful build and do not change the three selected
graph/arithmetic declarations. The remaining region-count scope is recorded
in [STATEMENT_FIDELITY.md](STATEMENT_FIDELITY.md).

## Files and verification

The [official submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/c01ec5db34b5b9be4a2ae9e610f3d2797665c1ec/CONTRIBUTING.md)
was checked on 9 December 2026. It requires a pinned Lean project, reproducible
dependencies, complete license, metadata, and an auditable Challenge matched
by the Solution. All submitted Lean sources need the module system and at most
10,000 lines. The Challenge must remain below 1,000 lines and 100 KiB and may
not import project-specific proof files. Only `propext`, `Quot.sound`, and
`Classical.choice` may be permitted. Challenge placeholders are allowed;
Solution proofs cannot depend on `sorryAx`, `Lean.ofReduceBool`, or custom
axioms.

The pinned environment is Lean `v4.36.0` with Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The original Mathlib manifest and
the upstream metadata schema are retained under `audit/`; their provenance is
in [SOURCES.json](../audit/SOURCES.json). This records the selected versions,
not a successful build.

Actual registration requires a public repository, an immutable commit, and
successful statement comparison, Lean kernel checking, independent kernel
checking, and editorial review. No such outcome follows from source review or
schema validation. Repository visibility has not been changed.

## Mechanical verification command

Lean `v4.36.0` includes Comparator and the exporter. On Linux with
`bubblewrap` installed, from the project root run:

```sh
lake comparator --config Palomar/comparator.json --paranoid
```

The ordinary command compares the selected statements, checks the permitted
axioms, and replays the proof in Lean's kernel. The `--paranoid` flag also
runs the checkers bundled with that toolchain: the paranoid Lean kernel,
Lean4Lean, NanoDa, con-leche, and con-ron. It uses `bwrap` for its sandbox
and requires the committed manifest. A missing prerequisite is a failure
to start, not successful verification. The workflow runs this command
after the proof build and axiom audit. It passed for the recorded verified
commit; the geometry modules are compiled and axiom-audited but are outside
the selected Comparator export.

These commands were checked against the
[v4.36.0 CLI help](https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/CLI/Help.lean)
and [implementation](https://github.com/leanprover/lean4/blob/v4.36.0/src/lake/Lake/CLI/Check.lean).
The former standalone Comparator repository is deprecated in favor of the
core command.

## Metadata

The root metadata must accurately describe the selected declarations and any
remaining scope differences. Use the upstream v0.4 format plus Palomar's
required classification, human maintainers, description, and source
relationships. AI work belongs under `automation`, not human authorship.

The [metadata template](../audit/formalization-template.yaml) is a starting
point, not a verification report. Populate `status.main_results` only from
the declarations actually selected by the Comparator configuration. Report
the observed build, axiom, and comparison results separately; leave unknown
values unknown. Do not translate absence of a textual `sorry` into a claim
that Lean accepted the file.

## Authoritative references

- [Palomar policy, immutable revision](https://github.com/PalomarRegistry/PalomarPolicy/blob/c01ec5db34b5b9be4a2ae9e610f3d2797665c1ec/CONTRIBUTING.md)
- [Upstream v0.4 schema, immutable revision](https://github.com/mathlib-initiative/formalization.yaml/blob/99c678e569c7c4c0772db297c5ddd5e4c9b6322e/schema/v0.4.schema.json)
- [Palomar minimum Lean version](https://github.com/PalomarRegistry/PalomarSubmission/blob/main/toolchains.json)
- [Comparator documentation](https://github.com/leanprover/comparator#comparator)
- [Mathlib environment at the selected revision](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)
