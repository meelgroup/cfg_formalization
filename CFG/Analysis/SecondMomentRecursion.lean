import CFG.Analysis.Accuracy

/-! # Second-moment recursion for a word

The first term of the recursion tracks the two children of the word's canonical
decomposition. The sum accounts for an early budget crossing when choosing a scale.
-/

namespace CFG.Analysis

open CoreCoupling RepetitionLaw Program
open scoped BigOperators ENNReal

variable {T N : Type} [Fintype T] [Fintype N] [DecidableEq T] [DecidableEq N]

/-- Second-moment recursion (`lem:second-moment-step`). For an internal state,
the second moment of the weight of `u ++ v` is bounded by the joint moment
of its canonical children and a sum over all generating occurrences. Here `b`
is the normalized charge and `rootMomentChildrenWeight` multiplies the two
word weights at a decomposition's child states. -/
theorem second_moment_recursion (G : CNFGrammar T N) (n nr ℓ α : ℕ) (A : N)
    (hℓ : 2 ≤ ℓ) (hfit : α + ℓ ≤ n)
    (e : Pseudocode.Decomp N) (he : e ∈ Pseudocode.decomps G A ℓ)
    (u v : List T) (hw : u ++ v ∈ Pseudocode.lang G A ℓ)
    (hu : u ∈ Pseudocode.lang G e.left e.k) (hv : v ∈ Pseudocode.lang G e.right (ℓ - e.k))
    (hc : Pseudocode.Canonical G A ℓ e (u ++ v)) :
    let μ := Pseudocode.repetition G n nr
    let d := Pseudocode.dLen ℓ e
    let b := fun o : Pseudocode.Occ T N => (Pseudocode.scanCharge G n nr A ℓ o : ℝ≥0∞) /
      (Pseudocode.cbar G A ℓ : ℝ≥0∞)
    rootMomentE μ (fun smp => rootMomentWordWeight (smp A α ℓ) (u ++ v) ^ 2) ≤
      rootMomentE μ (fun smp => rootMomentWordWeight (smp e.left α e.k) u ^ 2 *
        rootMomentWordWeight (smp e.right (α + e.k) (ℓ - e.k)) v ^ 2) +
      ENNReal.ofReal (4 * (d : ℝ) / (4 * (Pseudocode.kappa n ℓ : ℝ) - (ℓ : ℝ) / 2)) *
        ∑ o ∈ languageOccurrences G A ℓ, (b o / (Pseudocode.dLen ℓ o.e : ℝ≥0∞)) *
          rootMomentE μ (fun smp => rootMomentChildrenWeight smp α ℓ e u v *
            rootMomentChildrenWeight smp α ℓ o.e o.w1 o.w2) := by
  intro μ d b
  obtain ⟨hk, hkl⟩ := rootMoment_decomp_split G A ℓ e he
  rw [rootMoment_repetition_joint G n nr e.left e.right α e.k (α + e.k) (ℓ - e.k)
    hk (by omega) (Or.inl le_rfl) (fun S => rootMomentWordWeight S u ^ 2)
    (fun S => rootMomentWordWeight S v ^ 2)]
  apply (rootMoment_repetition_word_square_le G n nr ℓ α A hℓ hfit ⟨u ++ v, hw⟩ e he u v hu hv hc).trans
  refine add_le_add le_rfl ?_
  have hκ : 4 * ℓ ≤ Pseudocode.kappa n ℓ := by
    rw [← tables_kappa_eq G n nr ℓ (by omega) (by omega)]
    change 4 * ℓ ≤ (setup G n nr).val.kappa ℓ
    rw [setup_kappa G n nr ℓ (by omega) (by omega)]
    exact leastKappa_four_le n ℓ (by omega) (by omega)
  have hfactor : diagonalScaleFactor n ℓ d ≤
      ENNReal.ofReal (4 * (d : ℝ) / (4 * (Pseudocode.kappa n ℓ : ℝ) - (ℓ : ℝ) / 2)) := by
    apply (ENNReal.mul_le_mul_iff_right (a := 10 / 9) (by norm_num) (by finiteness)).1
    refine (scaled_diagonalFactor_le_real n ℓ d (by omega) hκ).trans_eq ?_
    rw [show (10 / 9 : ℝ≥0∞) = ENNReal.ofReal (10 / 9 : ℝ) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have charge (o : Pseudocode.Occ T N) :
      normalizedOccurrenceCharge G n nr ℓ A o / (Pseudocode.cbar G A ℓ : ℝ≥0∞) =
        b o / (Pseudocode.dLen ℓ o.e : ℝ≥0∞) := by
    simp only [normalizedOccurrenceCharge, b, ENNReal.div_eq_inv_mul]
    ac_rfl
  simp_rw [charge]
  exact mul_le_mul_left hfactor _

end CFG.Analysis
