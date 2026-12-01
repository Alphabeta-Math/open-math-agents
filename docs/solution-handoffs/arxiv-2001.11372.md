# Integration handoff: fused-Hecke kernel generation (arxiv-2001.11372)

This handoff proposes integration of an externally kernel-checked solution to
Crampé–Poulain d'Andecy, [arXiv:2001.11372v1](https://arxiv.org/abs/2001.11372v1),
Conjecture 9.2 (PDF p.42). It does not change the catalogue, register a site
statement, claim an official `check-proof` acceptance, or supply an author review
of the result. The standalone project and evidence are public. The verified source snapshot is
[d1b894e56a3f1a0a2286426035d00664564f4cee](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/tree/d1b894e56a3f1a0a2286426035d00664564f4cee):

- [Lean project, English LaTeX/PDF, and verification records](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean).
- [Published English PDF](https://getcurious.cc/downloads/fused-antisymmetrizer-kernel-and-centrality.pdf).
- [Exact closed statement candidate](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/d1b894e56a3f1a0a2286426035d00664564f4cee/submission/kernel/StatementCandidate.lean).
- [Exact closed proof candidate](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/d1b894e56a3f1a0a2286426035d00664564f4cee/submission/kernel/ProofCandidate.lean).

## Original question and exact scope

Let \(N\ge2\), \(n>N\), and \(k_1\ge\cdots\ge k_n>0\). The coefficient field is
\(\mathbb C(q)\) with indeterminate \(q\), or \(\mathbb C\) with nonzero \(q\)
such that \(q^2=1\) or \((q^2)^d\ne1\) for every positive integer \(d\).
In particular both \(q=1\) and \(q=-1\) are included. Use
\((T_i-q)(T_i+q^{-1})=0\).

For \(m_s=\sum_{i=1}^s k_i\), let \(e_s\) be the normalized block
q-symmetrizer and \(A_s=e_sH_{m_s}e_s\). Set \(r=N+1\) and

\[
a_r=\sum_{w\in S_r}(-q^{-1})^{\ell(w)}T_w,\qquad
\Gamma=\prod_{i=1}^r(T_{b_i}\cdots T_i),\qquad b_i=\sum_{j<i}k_j,\qquad
X=e_r\Gamma a_r\Gamma^{-1}e_r.
\]

Empty factors are the identity. Here \(\Gamma^{-1}\) is the algebra inverse.
The inclusion \(\iota_{r,n}\) places \(X\) on the first \(r\) blocks and
multiplies by the suffix block symmetrizer. For the actual fused tensor action
\(\rho_{N,n}\), the proved conclusion is

\[
\ker\rho_{N,n}=\langle\iota_{r,n}(X)\rangle_{\mathrm{two\text{-}sided}},\qquad
A_n/\langle\iota_{r,n}(X)\rangle\cong\operatorname{im}\rho_{N,n},
\]

with the isomorphism induced by that action. The Lean endpoint defines the
presentation-based Hecke algebra, projector corner, prefix braid, inclusion and
restricted action concretely. A tensor-basis equivalence and pointwise colour
reversal connect the Jimbo convention to the source convention. No kernel
classification, branching rule, nonvanishing assertion, or uninstantiated
representation interface is assumed. The quantum-group centralizer
identification is the source's Theorem 5.1; an independent Lean construction of
that centralizer is not claimed here. The formal quotient target is the actual
action's image.

This is Conjecture 9.2, rather than only the separate centrality Conjecture 9.3.
The base-level theorem additionally covers unordered positive blocks. The full
tower theorem retains the original decreasing-positive-block hypothesis.

## Proof mechanism and reuse

Ian Xiao's [bimodule string-diagram and parabolic Mackey theory](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean)
expresses the central relative norm \(Z\) as a transfer curl. The Mackey resolution
kills collision components and evaluates the surviving component to
\(e_rZe_r=\beta X\), where \(\beta=\prod_{i=1}^r[k_i]_{q^2}\).
A trace-dual matrix-unit calculation and first-column sign restriction give the
nonzero scalar \(s_\lambda/(\beta s_{\lambda-(1^r)})\) on every minimal kernel
block. The actual word representation proves the height cutoff. Corrected
sorted horizontal-strip predecessors and explicit positive intertwiners
propagate generation to every higher level. Higher included generators may be
nonscalar; compressed matrix units use nonzero support to prove the ideal claim.

Existing owner tensor, orbit-table and diagram proofs are reused with source,
artifact and axiom evidence. The 33 original centrality/compression source
bodies are unchanged; ten new native endpoints prove the kernel extension.
The [English–Lean map](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/d1b894e56a3f1a0a2286426035d00664564f4cee/verification/ENGLISH_LEAN_MAP.md)
records proof-method correspondence and necessary formal adaptations.

## Compilation and reproducibility

The standalone replay passed for all **43 registered endpoints**. It performed **67 exact-type/recursive-axiom checks**: 33 in the native workspace and 34 in the kernel workspace (24 reused suppliers plus ten new endpoints). Both closed original-question wrappers also compiled and passed their recursive audits.

| Workspace | Actual Lean | mathlib commit | TauCeti commit |
| --- | --- | --- | --- |
| native | Lean (version 4.36.0-rc2, x86_64-unknown-linux-gnu, commit b35cb10cf2ced51a2fd1880cfdbf75c71ab7a35a, Release) | `048fffa1dbcd080d3058fab41d8c188168595c22` | `b2350004c40546f72a9ed4f47921b94b9517174e` |
| kernel | Lean (version 4.37.0-rc1, x86_64-unknown-linux-gnu, commit 0b77e12952ad39077d80d8bd6b66d601f225c321, Release) | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` | `91605393c18907b1fc127e1cd437538ba3767ebd` |

- [Successful full replay receipt](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/d1b894e56a3f1a0a2286426035d00664564f4cee/evidence/workspace-verification/receipt.json), SHA256 `836997e73aab854c83beacb4560fdf22f559cc9ffcbbf62ef292d7ab00d6f08a`.
- [Closed-wrapper compiler/axiom receipt](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/d1b894e56a3f1a0a2286426035d00664564f4cee/evidence/kernel-submission/receipt.json), SHA256 `9999c21506ac8c91da8004dfb06cf481c01dfc0754d30c9f65f066b7885b275b`.
- [Verified compiled local closure](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/d1b894e56a3f1a0a2286426035d00664564f4cee/evidence/kernel-verified-local-closure.tar.gz): 76278778 bytes, 161 local module/version pairs, 747 files; SHA256 `6d716f1b79f5bf5dc274568865e17a91f5e6f5f267265cca91a6316b2e6a165d`.
- Canonical `FullKernelGeneration.lean` source SHA256 `f5c25640f694b6c69ea661d16c53a3208b76c0e584828d3cb443c615b0ff1b84`.
- Published twelve-page PDF SHA256 `2b70c804ffda37eab21b6221b88b0179ee286ae272f999415d1f221e717a6cfb`.

Only `propext`, `Classical.choice` and `Quot.sound` occur in the recursive axiom
audits. The source/artifact receipts and the replay use actual compiler outputs,
not an imports-only or lexical assurance. The wrappers apply the closed main
proof at its exact reviewed type and contain no `sorry`. Native Steps 2–4 and
the continuing coordinator's full dependency graph have passed; native Step 5
was deferred and is not claimed by the standalone replay.

For source reproduction, use the saved manifests and install both pinned Lean
toolchains and their dependencies/caches, then follow
[WORKSPACE_REPLAY.md](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/d1b894e56a3f1a0a2286426035d00664564f4cee/verification/WORKSPACE_REPLAY.md).
The fresh-clone command is `python3 scripts/verify-workspaces.py --fresh`.
It resolves saved within-repository paths relative to the new checkout, rebuilds
the selected local import closures and checks every endpoint's exact type and
recursive axioms. The compiled archive overlays the matching source checkout;
external libraries and toolchains remain pinned separately. Neither Lean version's
binary artifacts are imported into the other workspace.

## Requested site integration and remaining site decisions

This is a documentation/integration PR for maintainers, not an ordinary proof PR
or the `Write-up: arxiv-2001.11372` channel. The site currently lists this target
as unformalized. Its normal write-up validator requires an accepted proof and
nonroutine `confirmed` statement-review status. Those site statuses are not
created by external compilation evidence or the project's endpoint reviews.

The concrete next integration steps are:

1. Choose a supported checker environment for the exact pinned Lean 4.37,
   mathlib and TauCeti dependencies, or agree an explicit pinned external-proof
   verification contract. No unreviewed toolchain/dependency change is included
   in this PR and no checker waiver is requested.
2. Human-review and register the exact source-faithful statement. The linked
   closed standalone candidates are complete reference artifacts, not a change
   to the site's current statement registration protocol.
3. Submit the matching proof through the official checker once the statement
   and required imports are supported.
4. Obtain the site's independent statement-fidelity and prior-art review and
   maintainer sign-off before a separate normal write-up PR.

The evidence includes two independent English proof reviews and two native
endpoint reviews per translated item. These support scrutiny of the proposed
solution but do not substitute for the site's independent human review or a
worldwide-priority assessment. Bounded source checks found the original
conjecture still listed in Guilhot–Poulain d'Andecy,
[arXiv:2602.20861v1](https://arxiv.org/abs/2602.20861v1), Conjecture 6.11(a).
The project retains source corrections and reading limits in
[literature-errors.md](https://github.com/Alphabeta-Math/fused-antisymmetrizer-centrality-lean/blob/d1b894e56a3f1a0a2286426035d00664564f4cee/docs/kernel-generation/literature-errors.md).

Credit: Ian Xiao / Alphabeta-Math, with Codex-assisted English and Lean work.
Exploration and English review used GPT-6.1 Sol/high; native formalization used
GPT-6.2 Sol/high. Existing source and library contributions retain their stated
attribution and licenses.
