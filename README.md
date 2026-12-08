# Approximate counting for context-free grammars

This Lean 4 development formalizes `countCFG`, the paper’s randomized algorithm
for estimating how many distinct words of length `n` a context-free grammar
generates.

## Main theorem

[`CFG.countCFG_main`](CFG/Model/Theorem.lean#L94) formalizes `thm:main-new` from the
paper. It combines two guarantees for one run on a grammar in Chomsky normal
form with `n ≥ 2`, `0 < ε ≤ 1`, and `0 < δ ≤ 1/2`.

- **Accuracy.** With probability at least `1 − δ`, the estimate lies between
  `(1 − ε)` and `(1 + ε)` times the true count.
- **Running time.** Every outcome in the run’s support costs
  `O(g² n⁵ ε⁻² log₂(1/δ))` charged word operations, where `g` is the total number
  of terminals, nonterminals, and rules.

The theorem uses only `propext`, `Classical.choice`, and `Quot.sound`.

## Code and proofs

- [`CFG/Model/`](CFG/Model) defines the counting problem and the algorithm.
  [`Program.countCFG`](CFG/Model/Program.lean#L674) implements the setup, bounded
  sampling cores, and median selection. [`Run.cfgLaw`](CFG/Model/Run.lean#L71)
  gives the distribution of the output and cost when the program runs on
  independent fair bits. [`Operations.lean`](CFG/Model/Operations.lean) defines the
  paper’s block-level word-RAM charges.
- [`CFG/Interface/`](CFG/Interface) states the paper’s pseudocode and proves
  [that its output law agrees with the program’s](CFG/Interface/ProgramModel.lean#L725).
  [The interval encoding](CFG/Interface/Encoding.lean#L165) maps the paper’s inclusive
  interval `[i, j]` to start `i − 1` and length `j − i + 1`. The
  [sample and chart lemmas](CFG/Interface/Pseudocode.lean#L467) use these coordinates.
- [`CFG/Analysis/`](CFG/Analysis) contains the proofs. Start with
  [`Accuracy.lean`](CFG/Analysis/Accuracy.lean) for the sampling and concentration
  bounds and [`RunningTime.lean`](CFG/Analysis/RunningTime.lean) for the
  worst-case cost bound.
- [`CFG/Meta/`](CFG/Meta) checks the model’s dependencies and cost accounting.
  [`CFGTest/`](CFGTest) tests that attempts to bypass the cost checks are rejected.

## Paper lemmas

| Lemma | Result | Lean statement |
| --- | --- | --- |
| 3.1 | Mutation bound for marked subtrees | [`mutation_card_mul_le`](CFG/Analysis/Accuracy.lean#L22336) |
| 3.2 | Tree-shape bound | [`shapeWeight_le`](CFG/Analysis/Accuracy.lean#L9516) |
| 5.1 | Error probability of an uninterrupted core | [`count_success_tails`](CFG/Analysis/Accuracy.lean#L23468) |
| 5.2 | Probability that a core is interrupted | [`interruption_prob_le`](CFG/Analysis/Accuracy.lean#L23364) |
| 5.3 | Unbiased sampling weights | [`unbiased_atoms`](CFG/Analysis/UnbiasedAtoms.lean#L374) |
| 5.4 | Membership tests and stored charts | [`membership_tests_and_stored_charts`](CFG/Analysis/MembershipCosts.lean#L114) |
| 5.5 | Second-moment recursion | [`second_moment_recursion`](CFG/Analysis/SecondMomentRecursion.lean#L21) |
| 5.6 | Common subtrees | [`common_forest_moment`](CFG/Analysis/Accuracy.lean#L21425) |
| 5.7 | Mean and variance of the count at each state | [`stateCount_mean_variance`](CFG/Analysis/StateMoments.lean#L106) |
| 6.1 | Expected work of testing fresh samples | [`fresh_test_charge_le`](CFG/Analysis/FreshWork.lean#L29) |
| A.1 | First grid scale over budget | [`ideal_firstOverBudget_expect_le`](CFG/Analysis/Accuracy.lean#L16381) and [`scanCharge_le_half`](CFG/Analysis/Accuracy.lean#L15774) |

## Build

Run `lake build` from this directory. The
[toolchain file](lean-toolchain) pins Lean 4.35.0, and the
[manifest](lake-manifest.json) pins the dependencies. To download Mathlib’s
prebuilt objects, run `lake exe cache get` before building.
