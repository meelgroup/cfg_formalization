import CFG.Analysis.Accuracy

/-!
# Expected work of testing fresh occurrences

The paper's lemma `lem:fresh-work` sums the normalized charge of every occurrence retained
for testing, including occurrences subsequently rejected by the membership test.
-/

namespace CFG.Analysis

open scoped ENNReal BigOperators
open CoreCoupling RepetitionLaw Program

variable {T N : Type} [Fintype T] [Fintype N] [DecidableEq T] [DecidableEq N]

/-- Average over the shorter samples and the scale returned by `chooseScale`.
The fresh draw `keepEach` selects exactly the occurrences that reach the
membership test. Dividing their total charge by the common allowance normalizes it. -/
noncomputable def expectedFreshTestCharge (G : CNFGrammar T N) (n nr ℓ α : ℕ) (A : N) : ℝ≥0∞ :=
  rootMomentE (Pseudocode.repetition G n nr) (fun smp =>
    rootMomentE (Pseudocode.chooseScale G n nr smp A α ℓ) (fun j =>
      rootMomentE (Pseudocode.keepEach (Pseudocode.occurrences G smp A α ℓ)
        (fun o => Pseudocode.allZeros (Pseudocode.retainExp T n ℓ o j))) (fun kept =>
          ∑ o ∈ kept, (Pseudocode.scanCharge G n nr A ℓ o : ℝ≥0∞)))) / Pseudocode.cbar G A ℓ

/-- The expected normalized charge for testing fresh occurrences at an internal
state is at most `(4 + 10/9) κ + ℓ/2`, which is at most `21κ/4`. -/
theorem fresh_test_charge_le (G : CNFGrammar T N) (n nr ℓ α : ℕ) (A : N)
    (hℓ : 2 ≤ ℓ) (hα : α + ℓ ≤ n) :
    let κ : ℝ≥0∞ := Pseudocode.kappa n ℓ
    expectedFreshTestCharge G n nr ℓ α A ≤ (4 + 10 / 9) * κ + (ℓ : ℝ≥0∞) / 2 ∧
      (4 + 10 / 9) * κ + (ℓ : ℝ≥0∞) / 2 ≤ (21 / 4) * κ := by
  classical
  let κ : ℝ≥0∞ := Pseudocode.kappa n ℓ
  let base : ℝ≥0∞ := Pseudocode.cbar G A ℓ
  let μ := Pseudocode.repetition G n nr
  let stageZero := rootMomentE μ (idealStageZeroMass G n nr ℓ α A)
  have hk : 4 * ℓ ≤ Pseudocode.kappa n ℓ := by
    rw [← tables_kappa_eq G n nr ℓ (by omega) (by omega)]
    change 4 * ℓ ≤ (setup G n nr).val.kappa ℓ
    rw [setup_kappa G n nr ℓ (by omega) (by omega)]
    exact leastKappa_four_le n ℓ (by omega) (by omega)
  have hg : 0 < G.size := by
    have : Nonempty N := ⟨G.start⟩
    have hN : 0 < Fintype.card N := Fintype.card_pos
    unfold CNFGrammar.size
    omega
  have hb : base ≠ 0 := by
    have hpos : 0 < Pseudocode.cbar G A ℓ := by
      unfold Pseudocode.cbar
      have : 0 < ℓ := by omega
      positivity
    dsimp only [base]
    exact_mod_cast hpos.ne'
  have hbtop : base ≠ ⊤ := ENNReal.natCast_ne_top _
  have hzero : stageZero ≤ (10 / 9) * κ * base := by
    apply (ENNReal.mul_le_mul_iff_right (by norm_num : (9 : ℝ≥0∞) ≠ 0) (by norm_num)).mp
    have h := ideal_stageZero_bound G n nr ℓ α A hℓ hα
    have hcancel : (9 : ℝ≥0∞) * (10 / 9) = 10 := by
      rw [mul_comm, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
    simpa only [← mul_assoc, hcancel] using h
  have hhalf : ((ℓ / 2 : ℕ) : ℝ≥0∞) ≤ (ℓ : ℝ≥0∞) / 2 := by
    apply (ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)).mpr
    exact_mod_cast Nat.div_mul_le_self ℓ 2
  constructor
  · unfold expectedFreshTestCharge rootMomentE
    simp_rw [rootMoment_keepEach_sum]
    apply (ENNReal.div_le_iff hb hbtop).mpr
    calc
      _ ≤ ∑' smp, μ smp *
          ((4 * κ * base + base * (ℓ / 2 : ℕ)) + idealStageZeroMass G n nr ℓ α A smp) := by
        apply ENNReal.tsum_le_tsum
        intro smp
        gcongr
        have h := ideal_fresh_charge_le G n nr ℓ α A (by omega) (by omega) smp _
          (fun o ho => scanCharge_le_half G n nr ℓ A hℓ o
            (rootMoment_available_children G smp A α ℓ o ho).1)
        simpa only [κ, base, idealStageZeroMass, rootMomentE, Nat.cast_add, Nat.cast_mul,
          Nat.cast_ofNat] using h
      _ = 4 * κ * base + base * (ℓ / 2 : ℕ) + stageZero := by
        simp only [mul_add, ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul,
          stageZero, rootMomentE]
      _ ≤ 4 * κ * base + base * ((ℓ : ℝ≥0∞) / 2) + (10 / 9) * κ * base := by gcongr
      _ = _ := by
        change _ = ((4 + 10 / 9) * κ + (ℓ : ℝ≥0∞) / 2) * base
        ring
  · apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_add (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)
      (by finiteness : (10 / 9 : ℝ≥0∞) ≠ ⊤), ENNReal.toReal_ofNat, ENNReal.toReal_natCast]
    have hk' : (4 : ℝ) * ℓ ≤ (Pseudocode.kappa n ℓ : ℝ) := by exact_mod_cast hk
    linarith

theorem fresh_test_charge_le_budget (G : CNFGrammar T N) (n nr ℓ α : ℕ) (A : N)
    (hℓ : 2 ≤ ℓ) (hα : α + ℓ ≤ n) :
    expectedFreshTestCharge G n nr ℓ α A ≤ (21 / 4) * (Pseudocode.kappa n ℓ : ℝ≥0∞) := by
  obtain ⟨hcharge, hbudget⟩ := fresh_test_charge_le G n nr ℓ α A hℓ hα
  exact hcharge.trans hbudget

end CFG.Analysis
