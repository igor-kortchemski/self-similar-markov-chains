# Self-similar scaling limits of Markov chains on the positive integers

[![CI](https://github.com/igor-kortchemski/self-similar-markov-chains/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/igor-kortchemski/self-similar-markov-chains/actions/workflows/lean_action_ci.yml?query=branch%3Amain)

Lean 4 formalization of *Self-similar scaling limits of Markov chains on the positive integers* by
Jean Bertoin and Igor Kortchemski ([arXiv:1412.1068v2](https://arxiv.org/abs/1412.1068v2)),
published in *Ann. Appl. Probab.* 26 (2016), no. 4, 2556–2595,
[doi:10.1214/15-AAP1157](https://doi.org/10.1214/15-AAP1157). **All 20 numbered theorems,
propositions, lemmas and corollaries of the paper, and its Remark 4.10, are proved, some with the
corrections listed in the report. No result of the cited literature is assumed. The proofs use only
the axioms `propext`, `Classical.choice` and `Quot.sound`, with no `sorry` outside the Challenge.**
Links: [main statements](SelfSimilarMarkovChains/MainStatements.lean) ·
[correspondence record](FORMALIZATION_REPORT.md) · [verification](#verify).

## Main results

Let $X_n$ be a Markov chain on $\{1,2,\dots\}$ started from $n$, and let $(a_n)$ be regularly varying
with index $\gamma>0$. Assume that $a_n$ times the law of $\ln(X_n(1)/n)$ converges to a measure
$\Pi$, with convergence of the truncated first and second moments: (A1) and (A2). Let $\xi$ be the
associated Lévy process, $\Psi$ its Laplace exponent, $I_\infty=\int_0^\infty e^{\gamma\xi(s)}\,ds$,
and $Y$ the Lamperti transform of $\xi$, a self-similar Markov process with index $1/\gamma$. Let
$A_n^{(K)}$ be the first time at which $X_n$ is in $\{1,\dots,K\}$, a set that is accessible from
every state. Convergence of paths is in law for the Skorokhod $J_1$ topology.

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 1 | [`theorem1`](SelfSimilarMarkovChains/MainStatements.lean#L234) | if $\xi$ does not drift to $-\infty$, then $X_n(\lfloor a_nt\rfloor)/n$ converges to $Y$ |
| Theorem 2 | [`theorem2`](SelfSimilarMarkovChains/MainStatements.lean#L240) | if $\xi$ drifts to $-\infty$ and the upward jumps satisfy (A3), the same holds for the chain stopped at time $A_n^{(K)}$ |
| Theorem 3(i) | [`theorem3_i`](SelfSimilarMarkovChains/MainStatements.lean#L248) | the convergence of Theorem 2 holds jointly with that of $A_n^{(K)}/a_n$ to $I_\infty$ |
| Theorem 3(ii) | [`theorem3_ii`](SelfSimilarMarkovChains/MainStatements.lean#L258) | under (A4) and (6), $\mathbb E[A_n^{(K)}]/a_n\to1/\lvert\Psi(\gamma)\rvert$ |
| Theorem 4 | [`theorem4`](SelfSimilarMarkovChains/MainStatements.lean#L266) | under (A5), the chain that is not stopped converges to $Y$ |
| Theorem 5 | [`theorem5`](SelfSimilarMarkovChains/MainStatements.lean#L363) | for chains with asymptotically zero drift (mean jump $\sim c/n$, variance $\to s^2$, $r=-2c/s^2$), the limit is $s$ times a Bessel process, stopped at $0$ if $r>-1$; then $A_n^{(K)}/n^2$ converges in law to $1/(2s^2G)$ with $G$ a Gamma variable of parameter $(1+r)/2$, and its moments of order $q$ converge if $r>1$ |
| Corollary 5.6 | [`corollary5_6`](SelfSimilarMarkovChains/MainStatements.lean#L418) | scaling limits of the number of particles in a fragmentation-coagulation process |
| Remark 4.10 | [`remark4_10`](SelfSimilarMarkovChains/SectionStatements.lean#L162) | under the assumptions of Theorem 3(ii), the moments of order $q<\beta_0/\gamma$ of $A_n^{(K)}/a_n$ converge |
| not in the paper | [`besselCharacterization`](SelfSimilarMarkovChains/MainStatements.lean#L326) | for every real index, the law of the Bessel process used in Theorem 5 is the only solution of the Bessel martingale problem stopped at $0$ |

The links lead to the statements; the theorems are in [Results/](SelfSimilarMarkovChains/Results).
Results are numbered as in arXiv v2 and in the published version. The other results are Lemmas 3.2,
4.1, 4.2, 4.5 to 4.9, 5.3 and 5.4, Propositions 3.1, 5.1 and 5.2, and Corollary 4.4.

Theorems 1 to 4 are proved as printed. Theorem 5(iii) is proved for $1\le q<(1+r)/2$ with $2q\le p$,
where $p>2$ is the order of the moment in assumption (43): the second condition is needed and is
missing in the paper. Corollary 5.6 assumes in addition that $\Lambda(\{1\})=0$ and $\mu\ne0$. Seven of
the auxiliary statements are also corrected, and some printed proofs need repairs: see the report's
[Corrections to the paper](FORMALIZATION_REPORT.md#corrections-to-the-paper). The other remarks and the
open questions are not formalized.

## Where to start

- [Challenge.lean](Challenge.lean): Theorems 1 to 5, Corollary 5.6 and the Bessel characterization,
  with every definition they use, importing only Mathlib, in about 470 lines. Each `sorry` there is a
  deliberate hole: the proved declarations are exported by [Solution.lean](Solution.lean), and the
  two are compared.
- [MainStatements.lean](SelfSimilarMarkovChains/MainStatements.lean): the same statements and
  definitions in the library.
- [SectionStatements.lean](SelfSimilarMarkovChains/SectionStatements.lean) and
  [ApplicationStatements.lean](SelfSimilarMarkovChains/ApplicationStatements.lean): the other
  statements of Sections 3 and 4, and of Section 5.
- [Proofs/](SelfSimilarMarkovChains/Proofs) and
  [Applications/](SelfSimilarMarkovChains/Applications): the proofs.
- [random-trees-lean](https://github.com/igor-kortchemski/random-trees-lean) (v1.1.0, a Lake
  dependency): Skorokhod convergence, Lévy processes, Lamperti time changes and Foster estimates.

## Verify

The project pins Lean `v4.35.0`, Mathlib `v4.35.0` (commit `56a005855ea17e0b0958f73ec801ae140b0a1679`)
and random-trees-lean `v1.1.0` (commit `099711584b85c3fbd80ed0601fe9f370fe074f5f`); all dependencies
are locked in [lake-manifest.json](lake-manifest.json). Install Lean with the
[official guide](https://leanprover-community.github.io/install/project.html), then run:

```bash
git clone https://github.com/igor-kortchemski/self-similar-markov-chains.git
cd self-similar-markov-chains
lake exe cache get
lake build --wfail SelfSimilarMarkovChains Solution
```

Do not run `lake update`. To print the axioms of the main results:

```bash
{ echo 'import SelfSimilarMarkovChains'
  printf '#print axioms SelfSimilarMarkovChains.%s\n' theorem1 theorem2 theorem3_i theorem3_ii \
    theorem4 theorem5 corollary5_6 besselCharacterization; } > ../axioms.lean
lake env lean ../axioms.lean
```

Each should list only `propext`, `Classical.choice` and `Quot.sound`. On Linux with `bubblewrap`, the
command `lake comparator` checks that the declarations of [comparator.json](comparator.json) have
the same statements in the Challenge and in the Solution, use only the permitted axioms and are
accepted by Lean's kernel. The script `python3 -I scripts/local_compare.py ../compare-out`, with a
new or empty output folder outside the clone, makes the same comparison without a sandbox and also
replays the Solution in NanoDa. Neither is an official Palomar report. The
[CI workflow](.github/workflows/lean_action_ci.yml) runs the build above, elaborates the Challenge and
checks the axioms of the 23 theorems.

On 17 December 2026, on commit `c9b713c`, the CI and the submitter's Palomar full mechanical
preflight (profile `palomar-standard-v1`, request `fwohyt0zu9u4`) passed. The preflight compares the
declarations of comparator.json with the Challenge, checks their axioms and replays their proofs in
Lean's kernel, NanoDa and con-ron. Later commits change documentation only. Before publication, on
the same Lean files in a fresh clone with the pinned dependencies already compiled, the build with
warnings as errors, the axiom check of the 23 theorems, `lake comparator` and the local comparison
with its leanchecker and NanoDa replays had passed. The preflight is distinct from Palomar's own
verification of a submitted commit.

## How it was made

The formalization was produced with AI assistance under the direction of Igor Kortchemski, a
coauthor of the paper: Claude Code coordinated, and workers from several model families (Claude,
GPT, Kimi) wrote the proofs. The statements were audited against the paper by AI agents, then
approved by Igor Kortchemski on 17 December 2026, before the proofs, and did not change afterwards. Each
main result was audited again after its proof by an agent that had taken no part in it.
The Lean kernel checks the proofs; no human line-by-line review of the proofs is claimed.

## License and citation

The Lean code is licensed under [Apache-2.0](LICENSE). The license does not cover the paper, which
is not redistributed here. Maintainer: Igor Kortchemski. To cite the mathematics, cite the paper; to
cite this formalization, see [CITATION.cff](CITATION.cff) and give the commit used. Report problems
or propose changes through the
[issue tracker](https://github.com/igor-kortchemski/self-similar-markov-chains/issues) or a pull
request, keeping the pinned versions and the statements unchanged.
