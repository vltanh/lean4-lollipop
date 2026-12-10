# Palomar preparation and scope

The Challenge/Solution package selects four statements, including the full
unrestricted Euclidean lollipop region maximum. The expanded package passed
the complete Lean build, the 1,436-declaration proof-library axiom audit,
and the four-statement Comparator with all configured kernels at commit
[`2eee33f2fd181434b179223fc9eb0ce5d131d0d7`](https://github.com/vltanh/lean4-lollipop/commit/2eee33f2fd181434b179223fc9eb0ce5d131d0d7),
in [workflow run 48459643346](https://github.com/vltanh/lean4-lollipop/actions/runs/48459643346).
The exact outcomes appear in [VERIFICATION.md](VERIFICATION.md). Palomar
registration and external editorial approval are separate and are not claimed.

## Selected formal claims

The four declarations selected in
[the Comparator configuration](../Palomar/comparator.json) are:

1. `LollipopChallenge.twoGraph_bound`;
2. `LollipopChallenge.graphBound_isGreatest`;
3. `LollipopChallenge.graphBound_isGreatest_graphs`;
4. `LollipopChallenge.regionFormula_isEuclideanMaximum`.

The fourth statement is the original geometric target. A Euclidean
lollipop consists of a circle with arbitrary real center, positive radius,
and unit direction, together with the outward radial ray beginning at the
corresponding circle point. Regions are the actual `ConnectedComponents`
of the complement of the union of these subsets of `ℝ × ℝ`.

For every natural `n`, including zero, the statement asserts that every
arrangement has finitely many regions, that its region count is at most

\[
R(n)=\left\lfloor\frac{97n^2}{32}\right\rfloor-n+1-\varepsilon(n),
\]

and that an actual arrangement attains this number. Here
`ε(n) = 1` for residues `1, 2, 8, 14, 15` modulo `16`, and `0` otherwise.
There are no assumptions of general position, distinct centers or circles,
finite pair intersections, or absence of triple points. Coincident circles,
overlapping stems, and tangencies are included in the universal bound.

The supporting graph target is the unrestricted two-graph inequality in
[the proof manuscript](PROOF.md), Section 3: for every finite vertex set and
every pair of graphs (D,E), with (D) containing no (K_4) and (E) no
(K_5),

\[
|D|+|E|+|D\cap E|
\leq \max_{m_1+m_2+m_3+m_4=n}
\left(3\sum_{i<j}m_im_j-2m_1m_2\right),
\qquad m_i\in\mathbb N.
\]

The other two supporting statements give the exact arithmetic evaluation
of this graph maximum and characterize the greatest combined edge score
over actual graph pairs on `Fin n`. They include attaining multiplicities
and attaining graph pairs for every natural `n`.

The [Challenge](../Palomar/Challenge.lean) imports Mathlib only. Its
Euclidean carrier and region definitions are independent of the proof
library and are repeated verbatim in the
[Solution](../Palomar/Solution.lean). The Solution does not import the
Challenge's deliberate theorem placeholders. The proof developments supply
the pair-component bound, compact arc insertion with overlaps, actual
region counting, and explicit geometric attainment. All four Solution entry
points compiled and passed statement comparison, the permitted-axiom check,
and every configured kernel check on their exported dependency closure.

## Previously verified baseline

At commit `b50eefd60a34be748949fa3859489d24e291c538`,
[workflow run 48439806128](https://github.com/vltanh/lean4-lollipop/actions/runs/48439806128)
passed complete compilation, the axiom audit of 416 declarations under
`Lollipop`, and Comparator with `--paranoid` for all three selected theorem
names. Lean default, Lean paranoid, Lean4Lean, NanoDa, con-leche, and con-ron
accepted the exported solution. These historical results cover only the
three graph/arithmetic declarations selected at that revision. Their
[structured record](../audit/verification-graph-baseline.json) is retained
separately from the full geometric development's
[verification record](VERIFICATION.md). See also
[STATEMENT_FIDELITY.md](STATEMENT_FIDELITY.md).

## Files and verification

The [official submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/c01ec5db34b5b9be4a2ae9e610f3d2797665c1ec/CONTRIBUTING.md)
was checked on 9 December 2026. It requires a pinned Lean project, reproducible
dependencies, complete license, metadata, and an auditable Challenge matched
by the Solution. All submitted Lean sources need the module system, with at
most 10,000 lines per source file. The Challenge must remain below 1,000
lines and 100 KiB and may
not import project-specific proof files. Only `propext`, `Quot.sound`, and
`Classical.choice` may be permitted. Challenge placeholders are allowed;
Solution proofs cannot depend on `sorryAx`, `Lean.ofReduceBool`, or custom
axioms.

The pinned environment is:

| Component | Exact revision |
|---|---|
| Lean | `v4.36.0` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| TauCeti | `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` |
| Vendored PaperLib sources | `4573418837ba257bb7b870b5536c64527b803642` |

[TauCeti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0)
provides the imported semialgebraic component finiteness, planar separation,
crosscut, and connected-component results. The PaperLib planar-drawing Euler
theorem and its PaperLib-only
transitive imports are exact source copies from
[Google DeepMind's formal-papers repository](https://github.com/google-deepmind/formal-papers/tree/4573418837ba257bb7b870b5536c64527b803642).
Their upstream authorship and Apache-2.0 license are retained. The complete
seven-file list, upstream blob hashes, and copying scope appear in
[PaperLib-sources.json](../third_party/PaperLib-sources.json), with the
[upstream license](../third_party/PaperLib-LICENSE).

The committed Lake manifest pins transitive dependencies. The original
Mathlib manifest and upstream metadata schema are retained under `audit/`;
their provenance, including both added topology sources, is in
[SOURCES.json](../audit/SOURCES.json). These records identify source
versions. Observed build and checker results are recorded separately in
[VERIFICATION.md](VERIFICATION.md).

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
after the proof build and axiom audit. All gates passed for the complete
geometric development at the revision recorded above. Lean default, Lean
paranoid, Lean4Lean, NanoDa, con-leche, and con-ron accepted the four-statement
export. Lean4Lean reported 86,720 declarations; con-leche and con-ron each
reported 86,719 in verified mode. The run ended with `Your solution is okay!`.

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
- [TauCeti at the selected revision](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0)
- [PaperLib upstream source revision](https://github.com/google-deepmind/formal-papers/tree/4573418837ba257bb7b870b5536c64527b803642)
