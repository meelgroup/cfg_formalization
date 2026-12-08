import CFG.Analysis.Accuracy

/-! # Mean and variance of the count at an interval state

The random variable `stateCount` is the paper's weighted count in one uninterrupted
repetition. The result `stateCount_mean_variance` proves `lem:joint-block-new`
for every interval in the input. -/

namespace CFG.Analysis

open scoped BigOperators ENNReal

variable {T N : Type}

/-- The sum of inverse sampling probabilities at a state with head `A` and interval
coordinates `(a, ℓ)`. At the start state this is `Pseudocode.rootCount`. -/
def stateCount (smp : Pseudocode.Samples T N) (A : N) (a ℓ : ℕ) : ℕ :=
  ∑ p ∈ smp A a ℓ, 2 ^ p.2

variable [Fintype T] [Fintype N] [DecidableEq T] [DecidableEq N]

private theorem stateCount_eq_sum (G : CNFGrammar T N) (n nr : ℕ) (A : N) (a ℓ : ℕ)
    (smp : Pseudocode.Samples T N) (hs : smp ∈ (Pseudocode.repetition G n nr).support) :
    (stateCount smp A a ℓ : ℝ≥0∞) =
      ∑ w ∈ Pseudocode.lang G A ℓ, rootMomentWordWeight (smp A a ℓ) w := by
  unfold stateCount
  push_cast
  exact rootMoment_sample_sum_atoms _ _ ((rootMoment_repetition_valid G n nr smp hs) A a ℓ).1

/-- The count is unbiased at each interval state. -/
theorem stateCount_expectation (G : CNFGrammar T N) (n nr : ℕ) (A : N) (a ℓ : ℕ)
    (hℓ : 0 < ℓ) (hfit : a + ℓ ≤ n) :
    rootMomentE (Pseudocode.repetition G n nr) (fun smp => (stateCount smp A a ℓ : ℝ≥0∞)) =
      ((Pseudocode.lang G A ℓ).card : ℝ≥0∞) := by
  calc
    _ = rootMomentE (Pseudocode.repetition G n nr)
          (fun smp => ∑ w ∈ Pseudocode.lang G A ℓ, rootMomentWordWeight (smp A a ℓ) w) :=
      rootMoment_E_congr_support _ _ _ (stateCount_eq_sum G n nr A a ℓ)
    _ = _ := by
      rw [rootMoment_E_finset_sum, Finset.sum_congr rfl
        (fun w hw => rootMoment_repetition_atom_one G n nr ℓ A a w hℓ hfit hw)]
      simp

private theorem stateCount_second_moment_le (G : CNFGrammar T N) (n nr : ℕ) (A : N) (a ℓ : ℕ)
    (hℓ : 0 < ℓ) (hfit : a + ℓ ≤ n) :
    let m : ℝ≥0∞ := (Pseudocode.lang G A ℓ).card
    rootMomentE (Pseudocode.repetition G n nr) (fun smp => (stateCount smp A a ℓ : ℝ≥0∞) ^ 2) ≤
      m ^ 2 + m ^ 2 / 15 := by
  let K := Pseudocode.lang G A ℓ
  let m : ℝ≥0∞ := K.card
  let μ := Pseudocode.repetition G n nr
  let atom (w : List T) (smp : Pseudocode.Samples T N) := rootMomentWordWeight (smp A a ℓ) w
  calc
    _ = rootMomentE μ (fun smp => ∑ w ∈ K, ∑ v ∈ K, atom w smp * atom v smp) := by
      apply rootMoment_E_congr_support
      intro smp hs
      rw [stateCount_eq_sum G n nr A a ℓ smp hs, pow_two, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun w _ => Finset.mul_sum ..)
    _ = ∑ w ∈ K, ∑ v ∈ K, rootMomentE μ (fun smp => atom w smp * atom v smp) := by
      rw [rootMoment_E_finset_sum]
      exact Finset.sum_congr rfl (fun w _ => rootMoment_E_finset_sum μ K _)
    _ ≤ ∑ _w ∈ K, (m + m / 15) := by
      apply Finset.sum_le_sum
      intro w hw
      exact WordDerivation.variance_row_le_of_diagonal G n nr ℓ a A (by omega) hfit w hw
        (fun t hend => WordDerivation.canonical_diagonal_le_antichains G n nr (by omega)
          t.start t.tree t.canonical hend)
    _ = m ^ 2 + m ^ 2 / 15 := by
      rw [Finset.sum_const, nsmul_eq_mul]
      change m * (m + m / 15) = m ^ 2 + m ^ 2 / 15
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
      ring

/-- A second-moment bound gives a bound on the expected squared deviation from the mean. -/
private theorem centered_moment_le {Ω : Type} (μ : PMF Ω) (Y : Ω → ℕ) (m : ℕ) (v : ℝ≥0∞)
    (hmean : rootMomentE μ (fun s => (Y s : ℝ≥0∞)) = m)
    (hsq : rootMomentE μ (fun s => (Y s : ℝ≥0∞) ^ 2) ≤ (m : ℝ≥0∞) ^ 2 + v) :
    rootMomentE μ (fun s => ENNReal.ofReal (((Y s : ℝ) - m) ^ 2)) ≤ v := by
  let deviation (s : Ω) := ENNReal.ofReal (((Y s : ℝ) - m) ^ 2)
  let c : ℝ≥0∞ := 2 * m
  have shift (s : Ω) :
      deviation s + (Y s : ℝ≥0∞) * c = (Y s : ℝ≥0∞) ^ 2 + (m : ℝ≥0∞) ^ 2 := by
    have identity : ((Y s : ℝ) - m) ^ 2 + Y s * (2 * m) = (Y s : ℝ) ^ 2 + (m : ℝ) ^ 2 := by ring
    have h := congrArg ENNReal.ofReal identity
    rw [ENNReal.ofReal_add (sq_nonneg _) (by positivity),
      ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ENNReal.ofReal_mul (Nat.cast_nonneg (Y s)), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_pow (Nat.cast_nonneg (Y s)), ENNReal.ofReal_pow (Nat.cast_nonneg m)] at h
    simpa [deviation, c] using h
  have addE (f g : Ω → ℝ≥0∞) :
      rootMomentE μ (fun s => f s + g s) = rootMomentE μ f + rootMomentE μ g := by
    simp [rootMomentE, mul_add, ENNReal.tsum_add]
  have h := congrArg (rootMomentE μ) (funext shift)
  rw [addE, rootMoment_E_mul_const, hmean, addE,
    rootMoment_E_const_on_support μ _ _ (fun _ _ => rfl)] at h
  change rootMomentE μ deviation ≤ v
  apply (ENNReal.add_le_add_iff_right (show (m : ℝ≥0∞) * c ≠ ⊤ by dsimp [c]; finiteness)).mp
  calc
    _ = _ := h
    _ ≤ ((m : ℝ≥0∞) ^ 2 + v) + m ^ 2 := add_le_add hsq le_rfl
    _ = _ := by dsimp [c]; ring

/-- Every interval state has mean equal to its language size and variance at most
one fifteenth of the squared language size. The variance is written as the expected
squared deviation from that mean. -/
theorem stateCount_mean_variance (G : CNFGrammar T N) (n nr : ℕ) (A : N)
    (I : Interface.PaperInterval n) :
    let μ := Pseudocode.repetition G n nr
    let Y := fun smp => stateCount smp A I.offset I.length
    let m := (Pseudocode.lang G A I.length).card
    rootMomentE μ (fun smp => (Y smp : ℝ≥0∞)) = m ∧
      rootMomentE μ (fun smp => ENNReal.ofReal (((Y smp : ℝ) - m) ^ 2)) ≤ (m : ℝ≥0∞) ^ 2 / 15 := by
  obtain ⟨hℓ, hfit⟩ := (Interface.PaperInterval.coordinates I).property
  have hmean := stateCount_expectation G n nr A I.offset I.length hℓ hfit
  exact ⟨hmean, centered_moment_le _ _ _ _ hmean
    (stateCount_second_moment_le G n nr A I.offset I.length hℓ hfit)⟩

end CFG.Analysis
