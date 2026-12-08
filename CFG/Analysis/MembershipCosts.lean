import CFG.Analysis.Accuracy

/-!
# Membership tests and stored charts

The paper labels this result `lem:canonical-filter-new`. The test-cost sum counts
each decomposition generating the given word. For a stored internal word, the construction cost includes both the crossing cells and the copy
into the stored chart. All costs are measured by the program's operation counter.
-/

namespace CFG.Analysis

open CFG.Program CoreCoupling RepetitionLaw
open scoped BigOperators ENNReal

variable {T N : Type} [Fintype T] [Fintype N] [DecidableEq T] [DecidableEq N]

private theorem table_size_bounds (G : CNFGrammar T N) (n nr : ℕ) :
    let tb := Interface.tables G n nr
    1 ≤ tb.g ∧ tb.heads.length ≤ tb.g ∧ tb.bins.length ≤ tb.g := by
  have : Nonempty N := ⟨G.start⟩
  have hN : 0 < Fintype.card N := Fintype.card_pos
  have hh := card_heads_le G
  have hb := binRules_leafRules_length G.rules
  simp only [tables_g, tables_heads, tables_bins, CNFGrammar.size]
  omega

/-- The membership test includes the work of completing the crossing chart.
At a proper split its crossing rectangle has at most `d (ℓ - 1)` cells. The
remaining `d` cell allowances pay for the rule scans and the candidate setup. -/
private theorem membership_work_le (G : CNFGrammar T N) (n nr ℓ k : ℕ) (A : N)
    (ρ : BinRule N) (r₁ r₂ : Rec T N) (st : St) (hk : 1 ≤ k) (hkl : k < ℓ) :
    let tb := Interface.tables G n nr
    (memTest tb.theta tb A ℓ ρ k r₁ r₂ st).val.1.spent ≤
      st.spent + 64 * G.size * min k (ℓ - k) * ℓ ^ 2 := by
  intro tb
  obtain ⟨hg, hh, hb⟩ := table_size_bounds G n nr
  have hℓ : 2 ≤ ℓ := by omega
  let d := min k (ℓ-k)
  let r := (tb.binsOf A).length
  have hd : 1 ≤ d := le_min hk (by omega)
  have hr : r + 1 ≤ G.size := by
    have : Nonempty N := ⟨G.start⟩
    have hN : 0 < Fintype.card N := Fintype.card_pos
    have hbr := binRules_leafRules_length G.rules
    dsimp only [r, tb]
    rw [tables_binsOf_eq_filter]
    have hfilter := List.length_filter_le
      (fun (ρ : BinRule N) => decide (ρ.head = A)) (binRules G.rules)
    unfold CNFGrammar.size
    omega
  have hcells : k * (ℓ-k) ≤ d * (ℓ-1) := by
    dsimp only [d]
    by_cases h : k ≤ ℓ-k
    · rw [min_eq_left h]
      exact Nat.mul_le_mul_left _ (by omega)
    · rw [min_eq_right (by omega), Nat.mul_comm k]
      exact Nat.mul_le_mul_left _ (by omega)
  have hsetup : (32 + 24 * ℓ) + 32 * r + ℓ * (8 + 32 * r) ≤ d * (64 * G.size * ℓ) := calc
    _ = 32 * (r + 1) * (ℓ + 1) := by ring
    _ ≤ 32 * G.size * (2 * ℓ) := Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) (by omega)
    _ = 64 * G.size * ℓ := by ring
    _ ≤ _ := Nat.le_mul_of_pos_left _ hd
  have hcross := Nat.mul_le_mul_right (64 * G.size * ℓ) hcells
  have hcount := memTest_spent_le tb.theta tb A ℓ ρ k r₁ r₂ st hkl.le hℓ hg hh hb
  rw [show tb.g = G.size from tables_g G n nr] at hcount
  change _ ≤ st.spent + (32 + 24 * ℓ) + 32 * r + ℓ * (8 + 32 * r) + _ at hcount
  have hrows : ℓ - 1 + 1 = ℓ := by omega
  have htotal : d * (64 * G.size * ℓ) + d * (ℓ-1) * (64 * G.size * ℓ) =
      64 * G.size * d * ℓ ^ 2 := calc
    _ = d * (ℓ-1+1) * (64 * G.size * ℓ) := by ring
    _ = _ := by rw [hrows]; ring
  change _ ≤ st.spent + 64 * G.size * d * ℓ ^ 2
  omega

/-- A canonical membership test completes the crossing chart. Running that test and
copying its result into the stored chart together cost at most `128 g d ℓ²`,
where `d` is the shorter child length. This bound holds for every proper split. -/
theorem stored_chart_cost (G : CNFGrammar T N) (n nr ℓ k : ℕ) (A : N) (ρ : BinRule N)
    (r₁ r₂ : Rec T N) (st : St) (hk : 1 ≤ k) (hkl : k < ℓ) :
    let tb := Interface.tables G n nr
    let tested := (memTest tb.theta tb A ℓ ρ k r₁ r₂ st).val
    (storeChart tb.theta tb ℓ tested.1).val.spent ≤
      st.spent + 128 * G.size * min k (ℓ - k) * ℓ ^ 2 := by
  intro tb tested
  have hℓ : 2 ≤ ℓ := by omega
  obtain ⟨hg, hh, _⟩ := table_size_bounds G n nr
  have htest := membership_work_le G n nr ℓ k A ρ r₁ r₂ st hk hkl
  change tested.1.spent ≤ st.spent + 64 * G.size * min k (ℓ-k) * ℓ ^ 2 at htest
  have hcopy := storeChart_spent_le_uniform tb.theta tb ℓ tested.1 hℓ hg hh
  rw [show tb.g = G.size from tables_g G n nr] at hcopy
  have hd : 1 ≤ min k (ℓ-k) := le_min hk (by omega)
  have hdCopy := Nat.le_mul_of_pos_right (64 * G.size * ℓ ^ 2) hd
  nlinarith only [htest, hcopy, hdCopy]

/-- Creating a terminal word's chart costs at most `16 g` operations. -/
theorem terminal_chart_cost (G : CNFGrammar T N) (n nr : ℕ) (a : T) (st : St) :
    let tb := Interface.tables G n nr
    (terminalChart tb.theta tb a st).val.1.spent ≤ st.spent + 16 * G.size := by
  intro tb
  apply (terminalChart_spent tb.theta tb a st).trans
  have hheads := card_heads_le G
  have hrules := binRules_leafRules_length G.rules
  rw [tables_heads, tables_leaves]
  unfold CNFGrammar.size
  omega

open Classical in
/-- For a generated word, the weighted sum of membership-test costs is at most
the state's allowance. Decompositions after the canonical one use at most one
ninth of that allowance. Constructing the stored chart costs at most `128 g d ℓ²`
at a generating split with shorter child length `d`, and at most `16 g` for a
terminal word. -/
theorem membership_tests_and_stored_charts (G : CNFGrammar T N) (n nr ℓ : ℕ) (A : N)
    (w : List T) (hw : w ∈ Pseudocode.lang G A ℓ) :
    let all := (languageOccurrences G A ℓ).filter (fun o => o.word = w)
    let cost := fun o : Pseudocode.Occ T N =>
      (Pseudocode.testCost G n nr A ℓ o : ℝ≥0∞) / Pseudocode.dLen ℓ o.e
    let tb := Interface.tables G n nr
    (2 ≤ ℓ → (∑ o ∈ all, cost o) ≤ Pseudocode.cbar G A ℓ ∧
      (∑ o ∈ all.filter (fun o => ¬ Pseudocode.Canonical G A ℓ o.e o.word), cost o) ≤
        (Pseudocode.cbar G A ℓ : ℝ≥0∞) / 9) ∧
    (∀ e ∈ generatingCuts G A ℓ w, ∀ (r₁ r₂ : Rec T N) (st : St),
      let tested := (memTest tb.theta tb A ℓ ⟨e.idx, e.head, e.left, e.right⟩ e.k r₁ r₂ st).val
      (storeChart tb.theta tb ℓ tested.1).val.spent ≤
        st.spent + 128 * G.size * Pseudocode.dLen ℓ e * ℓ ^ 2) ∧
    (∀ a : T, w = [a] → ∀ st : St,
      (terminalChart tb.theta tb a st).val.1.spent ≤ st.spent + 16 * G.size) := by
  intro all cost tb
  refine ⟨?_, ?charts, fun a _ st => terminal_chart_cost G n nr a st⟩
  case charts =>
    intro e he r₁ r₂ st
    have he' := List.mem_toFinset.mp (Finset.mem_filter.mp he).1
    obtain ⟨hk, hkl⟩ := rootMoment_decomp_split G A ℓ e he'
    exact stored_chart_cost G n nr ℓ e.k A _ r₁ r₂ st hk hkl
  intro hℓ
  let can := fun o : Pseudocode.Occ T N => Pseudocode.Canonical G A ℓ o.e o.word
  let half : ℝ≥0∞ := ((128 * (G.size + Pseudocode.rA G A ^ 2) * ℓ ^ 2 : ℕ) : ℝ≥0∞)
  have hbar : (Pseudocode.cbar G A ℓ : ℝ≥0∞) = half + half := by
    unfold Pseudocode.cbar half
    push_cast
    ring
  have hcard : (all.filter can).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨hx,hcx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,hcy⟩ := Finset.mem_filter.mp hy
    obtain ⟨hx,hwx⟩ := Finset.mem_filter.mp hx
    obtain ⟨hy,hwy⟩ := Finset.mem_filter.mp hy
    exact languageOccurrences_canonical_inj G A ℓ ⟨hx,hcx⟩ ⟨hy,hcy⟩ (hwx.trans hwy.symm)
  have hcan : (∑ o ∈ all.filter can, cost o) ≤ half := calc
    _ ≤ ∑ _o ∈ all.filter can, half := by
      apply Finset.sum_le_sum
      intro o ho
      have hm := (Finset.mem_filter.mp (Finset.mem_filter.mp ho).1).1
      have he : o.e ∈ Pseudocode.decomps G A ℓ := by
        obtain ⟨e, he, himage⟩ := Finset.mem_biUnion.mp hm
        obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp himage
        exact List.mem_toFinset.mp he
      obtain ⟨hk, hkl⟩ := rootMoment_decomp_split G A ℓ o.e he
      have hd : Pseudocode.dLen ℓ o.e ≠ 0 := by unfold Pseudocode.dLen; omega
      apply (ENNReal.div_le_iff (by exact_mod_cast hd) (ENNReal.natCast_ne_top _)).mpr
      have htest : Pseudocode.testCost G n nr A ℓ o ≤
          64 * G.size * Pseudocode.dLen ℓ o.e * ℓ ^ 2 := by
        unfold Pseudocode.testCost
        simpa only [Nat.zero_add, Pseudocode.dLen] using
          membership_work_le G n nr ℓ o.e.k A ⟨o.e.idx, o.e.head, o.e.left, o.e.right⟩
            ⟨o.w1, o.e1, Pseudocode.trueChart G o.w1⟩ ⟨o.w2, o.e2, Pseudocode.trueChart G o.w2⟩
            ⟨0, 0, false⟩ hk hkl
      have hcap : Pseudocode.testCost G n nr A ℓ o ≤
          (128 * (G.size + Pseudocode.rA G A ^ 2) * ℓ ^ 2) * Pseudocode.dLen ℓ o.e := calc
        _ ≤ _ := htest
        _ = 64 * G.size * ℓ ^ 2 * Pseudocode.dLen ℓ o.e := by ring
        _ ≤ _ := by gcongr <;> omega
      dsimp only [half]
      exact_mod_cast hcap
    _ = ((all.filter can).card : ℝ≥0∞) * half := by simp [nsmul_eq_mul]
    _ ≤ 1 * half := by gcongr; exact_mod_cast hcard
    _ = half := one_mul _
  have hrejected : (∑ o ∈ all.filter (fun o => ¬ can o), cost o) ≤
      (Pseudocode.cbar G A ℓ : ℝ≥0∞) / 9 := by
    apply (ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by simp))).mpr
    rw [mul_comm]
    simpa only [all, cost, can, Finset.filter_filter] using
      rejected_word_charge_le G n nr ℓ A w hℓ hw
  refine ⟨?_, hrejected⟩
  rw [← Finset.sum_filter_add_sum_filter_not all can cost, hbar]
  apply add_le_add hcan (hrejected.trans ?_)
  rw [hbar]
  apply (ENNReal.div_le_iff (by norm_num) (by simp)).mpr
  calc half + half = half * 2 := (mul_two half).symm
       _ ≤ half * 9 := by gcongr; norm_num

end CFG.Analysis
