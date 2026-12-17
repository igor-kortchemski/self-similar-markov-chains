# Formalization report

Lean 4 formalization of *Self-similar scaling limits of Markov chains on the positive integers* by
Jean Bertoin and Igor Kortchemski.

## Scope

- **Paper and version.** arXiv:1412.1068v2, the latest arXiv version (e-print SHA-256
  `a66ae9bfa619abec3800773ccf4759c44547feaa72d41953d48e43bcfffc86a7`, PDF SHA-256
  `a7a5a9dd0566b1af1e753fb9cd337a9152a8c0d25fc0023b86cbd652767351bb`). Published in Ann. Appl.
  Probab. 26 (2016), no. 4, 2556–2595, DOI 10.1214/15-AAP1157, with the same numbering. Pages and
  equation numbers below are those of arXiv v2.
- **Declared scope.** The 20 numbered results: Theorems 1 to 5; Propositions 3.1, 5.1, 5.2; Lemmas 3.2,
  4.1, 4.2, 4.5, 4.6, 4.7, 4.8, 4.9, 5.3, 5.4; Corollaries 4.4, 5.6. Also Remark 4.10, which the paper
  uses for Theorem 5 and Corollary 5.6. All are proved, as corrected below. The other remarks and the
  open questions are outside the scope.
- **Added.** `besselCharacterization`, which justifies the definition of the Bessel process (S5).
- **Self-contained.** No result of the cited literature is taken as a hypothesis.
- **Library.** [random-trees-lean](https://github.com/igor-kortchemski/random-trees-lean) v1.1.0
  (Lake package `bgw`, namespace `BGW`), called "the library" below.

## Result correspondence

Declarations are in the namespace `SelfSimilarMarkovChains`. The theorem `name` is in
`SelfSimilarMarkovChains/Results/`, and its statement is a proposition with the same name and a
capital letter, such as `Theorem1` (`Theorem3i` and `Theorem3ii` for Theorem 3). Statements marked M
are in `MainStatements.lean`, S in `SectionStatements.lean`, A in `ApplicationStatements.lean`. The
proof modules are in `Proofs/`, unless another folder is given.

| Paper | Declaration | File | Proof module | Differences in the statement |
| --- | --- | --- | --- | --- |
| Theorem 1 | `theorem1` | M | `Theorem1` | none |
| Theorem 2 | `theorem2` | M | `Theorem2` | none |
| Theorem 3(i) | `theorem3_i` | M | `Theorem3_i` | also asserts that both times are almost surely finite |
| Theorem 3(ii) | `theorem3_ii` | M | `Theorem3_ii` | none |
| Theorem 4 | `theorem4` | M | `Theorem4` | none |
| Theorem 5 | `theorem5` | M | `Theorem5`, `Applications/ZeroDriftMoments` | every accessible set (S4); Bessel process (S5); corrected (C1) |
| Proposition 3.1 | `proposition3_1` | S | `Proposition3_1` | also asserts that $L_n$ does not explode |
| Lemma 3.2 | `lemma3_2` | S | `Lemma3_2` | equality of finite-dimensional laws |
| Lemma 4.1 | `lemma4_1` | S | `Lemma4_1` | corrected (C7) |
| Lemma 4.2 | `lemma4_2` | S | `Lemma4_2` | corrected (C3) |
| Corollary 4.4 | `corollary4_4` | S | `Corollary4_4` | corrected (C4) |
| Lemma 4.5 | `lemma4_5` | S | `Lemma4_5` | none |
| Lemma 4.6 | `lemma4_6` | S | `Lemma4_6` | for every exponent as in Lemma 4.1(i) |
| Lemma 4.7 | `lemma4_7` | S | `Lemma4_7` | uniform bound, stronger than the bound on the distance; corrected (C8) |
| Lemma 4.8 | `lemma4_8` | S | `Lemma4_8` | also asserts that the integrals are finite; corrected (C9) |
| Lemma 4.9 | `lemma4_9` | S | `Lemma4_9` | none |
| Remark 4.10 | `remark4_10` | S | `Remark4_10` | every accessible set (S4) |
| Proposition 5.1 | `proposition5_1` | A | `Proposition5_1` | corrected (C6); no mass at $1/e$ (S6) |
| Proposition 5.2 | `proposition5_2` | A | `Proposition5_2` | corrected (C5) |
| Lemma 5.3 | `lemma5_3` | A | `Lemma5_3` | none |
| Lemma 5.4 | `lemma5_4` | A | `Lemma5_4` | none |
| Corollary 5.6 | `corollary5_6` | M | `Corollary5_6` | corrected (C2); atoms of $\Lambda$ at $1-1/e$ allowed (S6) |

## Conventions and differences in the statements

- **S1. Chains.** $X_n$ is any process on any probability space with the given transition
  probabilities and $X_n(0)=n$ almost surely. $A_n^{(K)}$ is the first time $k\ge1$ at which it is in
  $\{1,\dots,K\}$; "accessible" allows time $0$.
- **S2. Convergence in law on $\mathbb D(\mathbb R_+,\mathbb R)$.** The paths are almost surely càdlàg, and $\mathbb E[F]$
  converges for every bounded measurable $F$ that is continuous for $J_1$. This topology is described
  by its convergent sequences, with time changes. Joint convergence with a real variable is defined
  in the same way.
- **S3. Limits.** (A1) is tested on the continuous functions on $[-\infty,\infty]$ that vanish near $0$.
  The Lévy process $\xi$ is given by its independent increments and their characteristic functions, and all
  its paths are càdlàg. The Lamperti transform is $0$ from time $I_\infty$ on. $L_n$ is built from its
  jump chain and exponential times, with value $+\infty$ after an explosion.
- **S4. Low states.** Theorem 5 and Remark 4.10 are proved for every accessible $\{1,\dots,K\}$, not only
  for a suitable or large $K$.
- **S5. Bessel processes.** Mathlib has no Bessel processes. The Bessel process of index $\nu$ started from
  $x>0$ and stopped at $0$ is defined as the Lamperti transform, with $\gamma=2$, of Brownian motion with
  drift $\nu$. The theorem `besselCharacterization` shows that its law exists and is the only solution of
  the martingale problem for $\frac12f''+\frac{2\nu+1}{2y}f'$ stopped at $0$, for every real $\nu$.
- **S6. Atoms at the truncation level.** The paper assumes $\Pi(\{-1,1\})=0$ for simplicity. In
  Proposition 5.1 this means $\mu(\{1/e\})=0$, which the Lean statement says. Corollary 5.6 is proved
  without the corresponding assumption $\Lambda(\{1-1/e\})=0$.

## Proof routes

- **Theorems 1, 2 and 3(i).** As in the paper, the chain read at the times of a Poisson process is a
  time change of the exponential of a process that converges to $\xi$ (Section 3). Convergence of the
  stopped chain and of its absorption time is proved at once, on compact time intervals, for a
  monotone scale equivalent to $(a_n)$ for which a power function satisfies a Foster–Lyapunov bound.
- **Lemma 4.8.** It is deduced from the argument of Theorem 3(i), by comparing Laplace transforms. In
  the paper, the theorem is deduced from the lemma.
- **Remark 4.10 and Theorem 3(ii).** A Foster–Lyapunov bound of order between $q$ and $\beta_0/\gamma$ and
  an estimate of the time spent in a finite set bound the moments. Uniform integrability gives
  Remark 4.10, and Theorem 3(ii) is its case $q=1$.
- **Theorem 4.** As in the paper, excursions from the low states do not reach height $\epsilon n$ before
  time $a_nt$. The probability of such an excursion is bounded by power estimates.
- **Theorem 5.** Parts (i) and (ii) follow from the general theorems, as in the paper. The law of
  $I_\infty$ is computed from an explicit Laplace transform and the martingale problem. The moments in
  (iii) are bounded by induction on their order, with the sharp constant, which covers the case
  $2q=p$.
- **Corollary 5.6.** The assumptions are checked as in the paper, for the image of the chain by
  $n\mapsto\lfloor n^d\rfloor$, with $d>1$ chosen so that the Lévy measure has no
  atom at $-1$. The results are then transferred back.

## Corrections to the paper

The corrected statements are proved in Lean. The counterexamples and the repairs of the printed proofs
below were checked on paper, not in Lean. These points are also in the published version.

### Statements

- **C1. Theorem 5(iii), p. 29.** The orders must also satisfy $2q\le p$, where $p$ is the exponent in (43),
  since (43) does not control higher moments of the jumps. For $p=3$, $r=5$ and $q=2$, one can have
  $\mathbb E[A_n^2]=\infty$. The case $q=1$ is not affected, since $p>2$.
- **C2. Corollary 5.6, p. 33.** One must assume that $\Lambda(\{1\})=0$ and $\mu\ne0$. If
  $\Lambda=\mu=\delta_1$, then $\xi(t)=t$, but the chain avoids $1$ up to time $nt$ with probability
  tending to $1/(1+t)$.
- **C3. Lemma 4.2(i), p. 15.** The bound holds for every exponent smaller than $\beta_0$, but can fail at
  $\beta_0$: for $a_n=n$ and $\beta_0=2$, take jumps from $n\ge3$ to $\lfloor n/2\rfloor$ with probability
  $1/n$ and to $n^2$ with probability $1/n^3$.
- **C4. Corollary 4.4, p. 15.** The same change of exponent. The Lean statement allows every exponent
  for which the bound of Lemma 4.2(i) holds.
- **C5. Proposition 5.2, p. 29.** (A3) and (A5) hold for exponents at most $p$, as for C1.
- **C6. Proposition 5.1, p. 26.** In the formula for $b$, the mass $\mu(\{1\})$ has a minus sign, and
  (A4) and (A5) hold for $\beta_0>\gamma$.
- **C7. Lemma 4.1(ii) and (iii), p. 14.** The integrals are over $\mathbb R$, not $(0,\infty)$.
- **C8. Lemma 4.7, p. 18.** The bound $\epsilon$ holds for $f\ge0$. For $f$ of any sign, it is $2\epsilon$. Also,
  the proof of Theorem 2 applies the lemma to a path whose limit at infinity can be a small positive
  number, not $0$. The Lean lemma keeps the limit $0$, and the Lean proof of Theorem 2 does not use it.
- **C9. Lemma 4.8, p. 20.** The set $\{1,\dots,M\}$ must be accessible.
- **Remark 4.11, p. 23** (not formalized). Assumption (6) is needed.

### Proofs

- **Lemma 4.8, p. 20.** The Potter bound for $i\le n$ should have an exponent smaller than $\gamma$, not
  $\gamma+1$.
- **Theorem 3(ii), p. 22.** The Potter bound needs two powers of $x$, one on each side of $\gamma$, and
  Corollary 4.4 is to be used at exponents smaller than $\beta_0$.
- **Remark 4.10, p. 22.** For moments of order $p>1$, the proof of Theorem 3(ii) does not apply as it
  is. Passing from a large $M$ to $K$ requires finite moments of order $p$ for the chain started from
  the states between $K$ and $M$, and Lemma 4.2(ii) only gives first moments.
- **Theorem 5(iii), p. 29.** The case $2q=p$ does not follow from Remark 4.10.
- **Corollary 5.6, p. 35.** The sums are over $k>(e-1)n$, and the two bounds are $2m/\mu(\mathbb N)$ and the
  printed one multiplied by $2^\beta$.

Misprints: in the proof of Theorem 4, $X_i(\tau_n)$ for $X_1(\tau_n)$, twice; in the proof of Lemma 4.9,
the factor $p_{n,k}$ is missing in the display after (34); in the proof of Lemma 5.3, $\Delta_n^p$ for
$\Delta_n$ in the expectation; in Corollary 5.6(iii), the last convergence is one of real numbers.

## Comparator target

[Challenge.lean](Challenge.lean) states Theorems 1 to 5, Corollary 5.6 and the Bessel characterization, with
all their definitions, and imports only Mathlib. [Solution.lean](Solution.lean) imports the proved
library. [comparator.json](comparator.json) selects these eight theorems and four facts used inside
definitions: `discreteMeasurableSpacePNat`, `pathFiltration_mono`, `pathFiltration_le` and
`measurable_coordinate`. The twelve `sorry` of the Challenge are the only ones in the repository.

## Verification

On 17 December 2026, on commit `c9b713c`, the CI and the submitter's Palomar full mechanical
preflight (profile `palomar-standard-v1`, request `fwohyt0zu9u4`) passed. The preflight compares the
declarations of comparator.json with the Challenge, checks their axioms and replays their proofs in
Lean's kernel, NanoDa and con-ron. Later commits change documentation only. Before publication, on
the same Lean files in a fresh clone with the pinned dependencies already compiled, the build with
warnings as errors, the axiom check of the 23 theorems, `lake comparator` and the local comparison
with its leanchecker and NanoDa replays had passed. The preflight is distinct from Palomar's own
verification of a submitted commit.

The axioms of the 23 theorems are `propext`, `Classical.choice` and `Quot.sound`.

## How the formalization was produced

The code and this report were written with AI assistance under the direction of Igor Kortchemski.
Claude Code coordinated; workers from the Claude, GPT and Kimi families wrote the proofs. Before any
proof, the statements were audited against the paper by independent agents, and those of the main
results were also translated back to mathematics by agents that saw only the Lean text. Igor
Kortchemski approved the statements, corrections included, on 17 December 2026, before the proofs,
and they did not change afterwards. After the proofs, Theorems 1 to 5, Corollary 5.6 and Remark 4.10
were audited again by an agent of a model family that had written no part of their proofs, and the
Bessel characterization by an independent agent of the Claude family (its proof is by GPT, assembled
by Claude Code). The other results were not audited again after their proofs. The corrections to the
paper were reviewed by an independent agent, then revised. Agent audits are not human peer review,
and no human line-by-line review of the proofs is claimed.
