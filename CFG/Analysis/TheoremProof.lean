import CFG.Interface.Pseudocode
import CFG.Interface.ProgramModel

/-!
# Proof of the main theorem from its accuracy and runtime bounds

The theorem pairs `countCFG_correct` with `countCFG_time` for the same law of
one run. Its constant comes from the runtime bound with a base-two logarithm.
-/

namespace CFG

/-- Combine the two guarantees of `thm:main-new` for the same run.
The runtime constant is uniform across all inputs. -/
theorem Analysis.countCFG_main_of_halves
    (hcorrect : ∀ {T N : Type} [Fintype T] [Fintype N] [DecidableEq T] [DecidableEq N]
      (G : CNFGrammar T N) (n : ℕ) (ε δ : ℝ),
      2 ≤ n → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 / 2 →
      ENNReal.ofReal (1 - δ) ≤ (Run.cfgLaw G n ε δ).toOuterMeasure
        {p | (1 - ε) * (wordCount G n : ℝ) ≤ ((Arlib.Computation.Charged.val p : ℚ) : ℝ) ∧
             ((Arlib.Computation.Charged.val p : ℚ) : ℝ) ≤ (1 + ε) * (wordCount G n : ℝ)})
    (htime : ∃ c : ℝ, 0 < c ∧
      ∀ {T N : Type} [Fintype T] [Fintype N] [DecidableEq T] [DecidableEq N]
        (G : CNFGrammar T N) (n : ℕ) (ε δ : ℝ),
        2 ≤ n → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 / 2 →
        ∀ p ∈ (Run.cfgLaw G n ε δ).support,
          (Arlib.Computation.Charged.steps Model.Operations.rate p : ℝ) ≤
            c * (G.size : ℝ) ^ 2 * (n : ℝ) ^ 5 * (ε ^ 2)⁻¹ * Real.logb 2 δ⁻¹) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {T N : Type} [Fintype T] [Fintype N] [DecidableEq T] [DecidableEq N]
        (G : CNFGrammar T N) (n : ℕ) (ε δ : ℝ),
        2 ≤ n → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 / 2 →
        ENNReal.ofReal (1 - δ) ≤ (Run.cfgLaw G n ε δ).toOuterMeasure
            {p | (1 - ε) * (wordCount G n : ℝ) ≤
                  ((Arlib.Computation.Charged.val p : ℚ) : ℝ) ∧
                 ((Arlib.Computation.Charged.val p : ℚ) : ℝ) ≤ (1 + ε) * (wordCount G n : ℝ)} ∧
          ∀ p ∈ (Run.cfgLaw G n ε δ).support,
            (Arlib.Computation.Charged.steps Model.Operations.rate p : ℝ) ≤
              c * (G.size : ℝ) ^ 2 * (n : ℝ) ^ 5 * (ε ^ 2)⁻¹ * Real.logb 2 δ⁻¹ := by
  obtain ⟨c, hc, htime⟩ := htime
  exact ⟨c, hc, fun G n ε δ hn hε₀ hε₁ hδ₀ hδ₁ =>
    ⟨hcorrect G n ε δ hn hε₀ hε₁ hδ₀ hδ₁, htime G n ε δ hn hε₀ hε₁ hδ₀ hδ₁⟩⟩

end CFG
