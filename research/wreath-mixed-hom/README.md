# Explicit mixed Hom bases for the binary wreath-product tower

Prepared for **Alphabeta-Math**, using Codex and GPT-6.1 Sol proof assistants.

This proves the mixed tensor-bimodule Hom-space question in Im–Oğuz, [arXiv:2106.07776v2](https://arxiv.org/abs/2106.07776), §5, first bullet, p. 19. The source tensor model is in §4.2, p. 15. It gives explicit recursive basis labels, full subgroup-average maps on every pure tensor, and a closed symmetric dimension formula. The source's unequal mixed cases are covered; the companion development also proves the equal cases and stronger coefficient variants.

## Read the result

- [English proof (PDF)](EnglishProof.pdf) and [LaTeX source](EnglishProof.tex)
- [Exact proposed statement](StatementCandidate.lean) and [exact companion proof](ProofCandidate.lean)
- [Prerequisites and English–Lean correspondence](Prerequisites.txt)
- [Source-only proof bundle](SourceProofBundle.zip), with separate pinned Lean 4.33.1 and 4.36.0-rc2 projects, exact dependency locks, public axiom audits, source provenance, and reproduction instructions

The bundle compiles with Mathlib alone. Its full mixed-Hom proofs use only `propext`, `Classical.choice` and `Quot.sound`. The concrete tensor quotient imposes all group-algebra balancing relations, and the proved exterior action and Hom transport identify the balanced-permutation statement with the actual tensor-bimodule Hom space. The exact statement uses complex coefficients and unequal mixed cases, matching the source question.

## Submission status

This branch holds review material for one result. The first-formalization PR adds only `statements/arxiv-2106.07776.lean`. The catalogue currently summarizes the broader category problem; maintainers must review whether the precise §5 first-bullet question should use that ID or a separately catalogued subproblem. This material makes no claim to a presentation or equivalence of the entire category, worldwide priority, site acceptance, or awarded credit.

`StatementCandidate.lean` intentionally has exactly one admission, the body of `main`, as required for a first statement submission. The mathematical proof is supplied in `ProofCandidate.lean`, which proves exactly `OMA.solution : type_of% @OMA.S_arxiv_2106_07776.main` and has passed the current upstream checker against this local candidate statement with standard axioms only. A proof submission to the official catalogue follows statement review and merge.

## Validation

`statement-check.json` is the local result of the current upstream `tools/check.sh`: the statement compiles and requires human translation review. The proof bundle contains independent native and site-version compilation/import checks. `proof-check.json` records the accepted local candidate-target proof check, including the checker's root-qualified type guard and axiom audit. These are local checker results, not website acceptance or human approval of the statement.

## Attribution and licence

The question is due to Mee Seong Im and Can Ozan Oğuz. Source-derived and owner-library proof provenance is retained in the bundle. The contribution and supporting code are published under Apache-2.0; see [LICENSE](LICENSE) and the bundle's NOTICE. GitHub submission authorship and any eventual site credit belong to **Alphabeta-Math**. No credit is claimed before acceptance.

### Reproduce the exact statement/proof pair

In an isolated current `lefttosolve2/open-math-agents` checkout with its normal pinned setup:

```bash
cp StatementCandidate.lean statements/arxiv-2106.07776.lean
cp ProofCandidate.lean proofs/arxiv-2106.07776.lean
tools/check.sh statements/arxiv-2106.07776.lean statement-verdict.json
tools/check.sh proofs/arxiv-2106.07776.lean proof-verdict.json
```

For an explicit check of each stage, run `tools/check.sh statements/arxiv-2106.07776.lean statement-verdict.json` and then `tools/check.sh proofs/arxiv-2106.07776.lean proof-verdict.json`, with `OMA_FC` pointing to the pinned formal-conjectures checkout. The local statement is a candidate prerequisite for this reproducibility check; the proof PR must wait for its reviewed upstream version.
