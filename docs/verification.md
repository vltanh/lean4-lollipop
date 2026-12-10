# Verification

## Pinned environment

| Component | Revision |
| --- | --- |
| Lean | `v4.36.0` |
| Mathlib | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| TauCeti | `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` |
| PaperLib | `4573418837ba257bb7b870b5536c64527b803642` |

[Lake manifest](../lake-manifest.json) ·
[PaperLib source provenance](../third_party/PaperLib-sources.json) ·
[Checker build references](../audit/toolchain-checkers.json)

## Local checks

Run from the repository root with the pinned toolchain and `bubblewrap`
on Linux.

~~~sh
export LAKE_CONFIG=.github/lake-cache.toml
lake exe cache get
lake cache get --package=TauCeti --repo=TauCetiProject/TauCeti \
  --rev=d91980bdc255e6e50506be147ad9bcb88eb9fcc0 \
  --service=tauceti-public --mappings-only
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake comparator --config Palomar/comparator.json --paranoid
~~~

The Challenge build reports expected `sorry` warnings for its theorem
placeholders. The axiom audit inspects the proof bodies in
`Lollipop`, the vendored `PaperLib` modules, and `Palomar.Solution`,
including private declarations. It permits `propext`,
`Classical.choice`, and `Quot.sound`.

The shared-definition check compares the Challenge's definition blocks with
the Solution and the rational generator definitions. [Audit script](../scripts/Audit.lean) · [Definition sync](../scripts/sync_challenge_defs.py)

Comparator checks the Solution declarations against the standalone
Challenge statements, checks their permitted axioms, and replays their
exported dependency closure. The paranoid command uses Lean's default
and paranoid kernels, Lean4Lean, NanoDa, con-leche, and con-ron.
The success message is `Your solution is okay!`.
[Comparator configuration](../Palomar/comparator.json) · [Statement alignment](STATEMENT_FIDELITY.md)

## CI records

The pinned records identify the checked commits, source fingerprints,
workflow runs, and individual checker outcomes. [Euclidean theorem and graph results](../audit/verification-results.json) · [Graph development](../audit/verification-graph-baseline.json)
