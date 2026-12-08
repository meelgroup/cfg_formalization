import CFG.Model.Prior
import CFG.Model.Run
import CFG.Meta.ModelClosure
import CFG.Analysis.TapeWindow
import CFG.Analysis.Accuracy
import CFG.Analysis.RunningTime
import CFG.Analysis.TheoremProof

/-!
# Theorem `thm:main-new`

> For a CFG `G` in CNF, an integer `n ≥ 2` in unary, and parameters `0 < ε ≤ 1` and
> `0 < δ ≤ 1/2`, `countCFG(G, n, ε, δ)` (Algorithm `alg:counter-new`) returns an
> estimate `est` satisfying
> `Pr[est ∈ (1 ± ε)|L_n(G)|] ≥ 1 − δ`. Its worst-case running time is
> `O(g² n⁵ ε⁻² log₂(δ⁻¹))`.

Both claims are operators applied to the **same** law `Run.cfgLaw G n ε δ`, the
distribution of one charged run of `Program.countCFG` on independent fair bits:

* `countCFG_correct` — accuracy, a claim that can fail: the probability that the
  estimate `Charged.val p` lies in the closed interval `[(1−ε)N, (1+ε)N]`, with
  `N = wordCount G n = |L_n(G)|` (distinct words), is at least `1 − δ`.
* `countCFG_time` — worst-case running time, a claim that cannot fail: one constant
  `c > 0`, chosen before every input, bounds the word-operation count
  `Charged.steps rate p` of **every** outcome `p` in the support of the run by
  `c · g² · n⁵ · ε⁻² · log₂(δ⁻¹)`.  The count covers the shared setup, the Line-2 test,
  all `n_s` bounded cores, the numerator copies and the median selection.
* `countCFG_main` — the theorem as the paper states it: one constant, both claims.

The hypotheses are exactly the paper's: `2 ≤ n`, `0 < ε ≤ 1`, `0 < δ ≤ 1/2`, and `G` in
CNF. The grammar type carries a duplicate-free rule list in any order.
`N > 0` is not assumed (Line 2 handles `N = 0`).  `Prior` is empty: no borrowed result
is assumed.

**Unit of time.**  `Charged.steps rate` counts the paper's block-level word-RAM
charges (`Model/Operations.lean`): each block is charged the appendix's figure,
multi-word root updates `512n`, setup tasks `384(n+g)`, numerator copies and
selection `O(n)` per core output.  That each block runs within its figure on a literal
`W`-bit word RAM is the paper's accounting and is not formalised (no instruction-level
RAM, no overflow argument).  `n_r` and `n_s` are computed from `ε, δ` uncharged.

**Interpretation obligation.**  `Run.cfgLaw` draws fair bits only in a finite window
(`n_s` cores × `θ` positions). The theorem `countCFG_tape_window` states that a run cannot observe
anything outside that window, so the finite tape is the paper's sequence of independent
fair bits as far as the run is concerned.
-/

namespace CFG

open Arlib.Computation (Charged Coins)
open CFG.Model.Operations

/-- **Interpretation obligation for `Run.cfgLaw`.**  A run of `countCFG` with `n_s = ns`
cores reads no random bit outside the window `{(i, k) : i < ns, k < θ}`: two bit
families that agree on the window give the same charged run (value and cost).  (Core
`i` reads its bits `(i, 0), (i, 1), …`, and each read is a separate block of 16 charged
operations inside a core charged at most `θ`.) -/
theorem countCFG_tape_window {T N : Type} [Fintype T] [Fintype N] [DecidableEq T]
    [DecidableEq N] (G : CNFGrammar T N) (n nr ns : ℕ) (c c' : Coins (ℕ × ℕ))
    (h : ∀ i k, i < ns → k < Program.coreLimit G.size n nr →
      ((i, k) ∈ c.heads' ↔ (i, k) ∈ c'.heads')) :
    Program.countCFG G n nr ns c = Program.countCFG G n nr ns c' :=
    CFG.Analysis.countCFG_tape_window_proof (T := T) (N := N) G n nr ns c c' h

/-- **Accuracy of `countCFG`** (`thm:main-new`, first claim): with probability at least
`1 − δ` over the random bits of one run, `(1 − ε)|L_n(G)| ≤ est ≤ (1 + ε)|L_n(G)|`. -/
theorem countCFG_correct (hprior : Prior) {T N : Type} [Fintype T] [Fintype N]
    [DecidableEq T] [DecidableEq N] (G : CNFGrammar T N) (n : ℕ) (ε δ : ℝ)
    (hn : 2 ≤ n) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2) :
    ENNReal.ofReal (1 - δ) ≤ (Run.cfgLaw G n ε δ).toOuterMeasure
      {p | (1 - ε) * (wordCount G n : ℝ) ≤ ((Charged.val p : ℚ) : ℝ) ∧
           ((Charged.val p : ℚ) : ℝ) ≤ (1 + ε) * (wordCount G n : ℝ)} :=
    CFG.Analysis.countCFG_correct_proof hprior (T := T) (N := N) G n ε δ hn hε₀ hε₁ hδ₀ hδ₁

/-- **Worst-case running time of `countCFG`** (`thm:main-new`, second claim): a single
absolute constant `c > 0` such that every run, on every outcome of its random bits,
performs at most `c · g² n⁵ ε⁻² log₂(δ⁻¹)` word operations. -/
theorem countCFG_time (hprior : Prior) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {T N : Type} [Fintype T] [Fintype N] [DecidableEq T] [DecidableEq N]
        (G : CNFGrammar T N) (n : ℕ) (ε δ : ℝ),
        2 ≤ n → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 / 2 →
        ∀ p ∈ (Run.cfgLaw G n ε δ).support,
          (Charged.steps rate p : ℝ) ≤
            c * (G.size : ℝ) ^ 2 * (n : ℝ) ^ 5 * (ε ^ 2)⁻¹ * Real.logb 2 δ⁻¹ :=
    CFG.Analysis.countCFG_time_proof hprior

/-- **Theorem `thm:main-new`.**  There is an absolute constant `c > 0` such that for every
CNF grammar `G` (`g = G.size`), every `n ≥ 2`, `0 < ε ≤ 1` and `0 < δ ≤ 1/2`, one run of
`countCFG(G, n, ε, δ)` returns `est ∈ (1 ± ε)|L_n(G)|` with probability at least `1 − δ`,
and on every outcome of its random bits performs at most `c · g² n⁵ ε⁻² log₂(δ⁻¹)` word
operations. -/
theorem countCFG_main (hprior : Prior) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {T N : Type} [Fintype T] [Fintype N] [DecidableEq T] [DecidableEq N]
        (G : CNFGrammar T N) (n : ℕ) (ε δ : ℝ),
        2 ≤ n → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 / 2 →
        ENNReal.ofReal (1 - δ) ≤ (Run.cfgLaw G n ε δ).toOuterMeasure
            {p | (1 - ε) * (wordCount G n : ℝ) ≤ ((Charged.val p : ℚ) : ℝ) ∧
                 ((Charged.val p : ℚ) : ℝ) ≤ (1 + ε) * (wordCount G n : ℝ)} ∧
          ∀ p ∈ (Run.cfgLaw G n ε δ).support,
            (Charged.steps rate p : ℝ) ≤
              c * (G.size : ℝ) ^ 2 * (n : ℝ) ^ 5 * (ε ^ 2)⁻¹ * Real.logb 2 δ⁻¹ :=
    CFG.Analysis.countCFG_main_of_halves (countCFG_correct hprior) (countCFG_time hprior)

end CFG

#modelClosureOfType CFG.countCFG_main
#print axioms CFG.countCFG_main

#surplusIn CFG.Model from CFG.countCFG_main
