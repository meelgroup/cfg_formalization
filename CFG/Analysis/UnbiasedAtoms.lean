import CFG.Analysis.StateMoments
import CFG.Analysis.StateBitWindow

/-! # Unbiased sampling factors

The paper labels this result `lem:unbiased-atoms-new`.
Each selected terminal word or available canonical occurrence contributes its
retention indicator divided by its retention probability. An unavailable
canonical occurrence contributes one. Fixing the random bits at disjoint states
fixes their sampling functions of the incoming table.
-/

namespace CFG.Analysis

open scoped ENNReal
open CFG.Interface

private theorem keep_product {ι : Type} [DecidableEq ι] (μ : ι → PMF Bool)
    (f : ι → Bool → ℝ≥0∞) (hf : ∀ i, rootMomentE (μ i) (f i) = 1)
    (xs : List ι) (hn : xs.Nodup) (done kept : Finset ι)
    (hd : ∀ i ∈ xs, i ∉ done) (hk : kept ⊆ done) :
    rootMomentE (xs.foldlM (rootMomentKeepStep μ) kept)
      (fun K => ∏ i ∈ xs.toFinset ∪ done, f i (decide (i ∈ K))) =
      ∏ i ∈ done, f i (decide (i ∈ kept)) := by
  classical
  induction xs generalizing done kept with
  | nil =>
    simp only [List.foldlM_nil, List.toFinset_nil, Finset.empty_union]
    exact rootMoment_expect_pure _ _
  | cons a xs ih =>
    obtain ⟨ha, hn⟩ := List.nodup_cons.mp hn
    have had := hd a List.mem_cons_self
    have hak : a ∉ kept := fun h => had (hk h)
    have htail : ∀ i ∈ xs, i ∉ insert a done := by
      intro i hi
      simp only [Finset.mem_insert, not_or]
      exact ⟨fun h => ha (h ▸ hi), hd i (List.mem_cons_of_mem _ hi)⟩
    have hset : (a :: xs).toFinset ∪ done = xs.toFinset ∪ insert a done := by ext; simp
    rw [hset, List.foldlM_cons]
    change rootMomentE ((rootMomentKeepStep μ kept a).bind _) _ = _
    rw [rootMoment_E_bind]
    unfold rootMomentKeepStep
    rw [rootMoment_expect_map]
    have hpoint (b : Bool) :
        rootMomentE (xs.foldlM (rootMomentKeepStep μ) (if b then insert a kept else kept))
          (fun K => ∏ i ∈ xs.toFinset ∪ insert a done, f i (decide (i ∈ K))) =
          f a b * ∏ i ∈ done, f i (decide (i ∈ kept)) := by
      have hsub : (if b then insert a kept else kept) ⊆ insert a done := by
        cases b
        · exact hk.trans (Finset.subset_insert _ _)
        · exact Finset.insert_subset_insert _ hk
      rw [ih hn (insert a done) _ htail hsub, Finset.prod_insert had]
      cases b with
      | false => simp [hak]
      | true =>
        simp only [ite_true, Finset.mem_insert_self, decide_true]
        congr 1
        apply Finset.prod_congr rfl
        intro i hi
        have hia : i ≠ a := fun h => had (h ▸ hi)
        simp [hia]
    calc
      _ = rootMomentE (μ a) (fun b => f a b * ∏ i ∈ done, f i (decide (i ∈ kept))) :=
        rootMoment_E_congr_support _ _ _ (fun b _ => hpoint b)
      _ = _ := by rw [rootMoment_E_mul_const, hf, one_mul]

private theorem normalized_keep_product {ι : Type} [DecidableEq ι]
    (s : Finset ι) (e : ι → ℕ) (marked : ι → Prop) [DecidablePred marked] :
    rootMomentE (Pseudocode.keepEach s (fun i => Pseudocode.allZeros (e i))) (fun K =>
      ∏ i ∈ s.filter marked, if i ∈ K then (2 : ℝ≥0∞) ^ e i else 0) = 1 := by
  classical
  let f (i : ι) (b : Bool) : ℝ≥0∞ := if marked i then (if b then 2 ^ e i else 0) else 1
  have hf (i : ι) : rootMomentE (Pseudocode.allZeros (e i)) (f i) = 1 := by
    by_cases h : marked i
    · simp [rootMomentE, f, h, tsum_fintype, rootMoment_retention_cancel]
    · exact rootMoment_E_const_on_support _ _ 1 (fun x _ => by simp [f, h])
  have h := keep_product (fun i => Pseudocode.allZeros (e i)) f hf s.toList s.nodup_toList ∅ ∅
    (by simp) (by simp)
  change rootMomentE (s.toList.foldlM (rootMomentKeepStep _) ∅) _ = 1
  simpa [f, Finset.prod_filter] using h

variable {T N : Type} [Fintype T] [Fintype N] [DecidableEq T] [DecidableEq N]

open Classical in
/-- Product of the paper's factors over the distinct marked words at one state.
At a leaf the factor is the word weight. At an internal state the unique
available canonical occurrence contributes the word weight divided by the
product of the two children's weights. Words missing a child contribute one. -/
noncomputable def stateAtomProduct (G : CNFGrammar T N) (q : RootMomentCell N)
    (words : Finset (List T)) (previous : Pseudocode.Samples T N)
    (sample : Pseudocode.Sample T) : ℝ≥0∞ :=
  if q.2.2 = 1 then
    ∏ w ∈ (Pseudocode.lang G q.1 1).filter (· ∈ words), rootMomentWordWeight sample w
  else
    ∏ o ∈ (Pseudocode.occurrences G previous q.1 q.2.1 q.2.2).filter
      (fun o => Pseudocode.Canonical G q.1 q.2.2 o.e o.word ∧ o.word ∈ words),
      rootMomentWordWeight sample o.word / (2 : ℝ≥0∞) ^ (o.e1 + o.e2)

omit [Fintype N] in
theorem stateAtomProduct_empty (G : CNFGrammar T N) (q : RootMomentCell N)
    (smp : Pseudocode.Samples T N) (S : Pseudocode.Sample T) :
    stateAtomProduct G q ∅ smp S = 1 := by
  classical
  simp [stateAtomProduct]

omit [Fintype N] in
/-- In a valid table the denominator in an internal factor is the product of
the canonical child weights used in the manuscript. -/
theorem atom_denominator_eq_children (G : CNFGrammar T N) (smp : Pseudocode.Samples T N)
    (hv : rootMomentValidTable G smp) (A : N) (a ℓ : ℕ) (o : Pseudocode.Occ T N)
    (ho : o ∈ Pseudocode.occurrences G smp A a ℓ) :
    (2 : ℝ≥0∞) ^ (o.e1 + o.e2) = rootMomentChildrenWeight smp a ℓ o.e o.w1 o.w2 := by
  obtain ⟨_, h₁, h₂⟩ := rootMoment_available_children G smp A a ℓ o ho
  rw [pow_add, rootMomentChildrenWeight, rootMoment_wordWeight_present _ _ _ h₁ (hv _ _ _).2,
    rootMoment_wordWeight_present _ _ _ h₂ (hv _ _ _).2]

/-- The one-state product has conditional mean one for every incoming valid sample table. -/
theorem stateAtomProduct_expectation (G : CNFGrammar T N) (n nr : ℕ) (hn : 0 < n)
    (q : RootMomentCell N) (words : Finset (List T)) (smp : Pseudocode.Samples T N)
    (hv : rootMomentValidTable G smp) :
    rootMomentE (Pseudocode.sampleState G n nr smp q.1 q.2.1 q.2.2)
      (stateAtomProduct G q words smp) = 1 := by
  classical
  obtain ⟨A, a, ℓ⟩ := q
  by_cases hℓ : ℓ = 1
  · subst ℓ
    let e := Pseudocode.terminalExp G n A
    change rootMomentE
      ((Pseudocode.keepEach (Pseudocode.lang G A 1) (fun _ => Pseudocode.allZeros e)).map
        (fun K => K.image fun w => (w, e))) _ = 1
    rw [rootMoment_expect_map]
    simpa only [Function.comp_def, stateAtomProduct, ite_true, rootMoment_terminal_indicator] using
      normalized_keep_product (Pseudocode.lang G A 1) (fun _ => e) (· ∈ words)
  · unfold Pseudocode.sampleState
    simp only [ite_eq_right hℓ]
    change rootMomentE ((Pseudocode.chooseScale G n nr smp A a ℓ).bind
      (Pseudocode.sampleInternal G n smp A a ℓ)) _ = 1
    rw [rootMoment_E_bind]
    apply rootMoment_E_const_on_support
    intro j _
    let occ := Pseudocode.occurrences G smp A a ℓ
    let e (o : Pseudocode.Occ T N) := Pseudocode.retainExp T n ℓ o j
    let marked (o : Pseudocode.Occ T N) : Prop :=
      Pseudocode.Canonical G A ℓ o.e o.word ∧ o.word ∈ words
    change rootMomentE ((Pseudocode.keepEach occ (fun o => Pseudocode.allZeros (e o))).map
      (rootMomentStore G n A ℓ j)) _ = 1
    rw [rootMoment_expect_map]
    refine (rootMoment_E_congr_support _ _ _ ?_).trans (normalized_keep_product occ e marked)
    intro K hK
    have hsub := rootMoment_keepEach_subset occ K _ hK
    change (if ℓ = 1 then _ else _) = _
    rw [ite_eq_right hℓ]
    apply Finset.prod_congr rfl
    intro o ho
    obtain ⟨ho, hc, _⟩ := Finset.mem_filter.mp ho
    rw [rootMoment_store_word_indicator G n smp hv A a ℓ j o ho hc K hsub]
    by_cases h : o ∈ K
    · simp only [ite_eq_left h, rootMoment_storeExp_add n ℓ j o
        (rootMoment_available_grid_pos G n hn smp A a ℓ j o ho), pow_add _ _ (o.e1 + o.e2)]
      exact ENNReal.mul_div_cancel_right (by positivity) (by finiteness)
    · simp [h]

open Classical in
private noncomputable def conditionedSample (G : CNFGrammar T N) (n nr : ℕ)
    (U : Set (RootMomentCell N)) (fixed : RootMomentCell N → ℕ → Bool)
    (smp : Pseudocode.Samples T N) (q : RootMomentCell N) : PMF (Pseudocode.Sample T) :=
  if q ∈ U then PMF.pure (sampleStateFromBits G n nr q smp (fixed q))
  else Pseudocode.sampleState G n nr smp q.1 q.2.1 q.2.2

private noncomputable def atomStep (G : CNFGrammar T N) (n nr : ℕ)
    (D : RootMomentCell N → Finset (List T)) (U : Set (RootMomentCell N))
    (fixed : RootMomentCell N → ℕ → Bool) (x : Pseudocode.Samples T N × ℝ≥0∞) (q : RootMomentCell N) :=
  (conditionedSample G n nr U fixed x.1 q).map fun S =>
    (rootMomentPut q.1 q.2.1 q.2.2 x.1 S, stateAtomProduct G q (D q) x.1 S * x.2)

/-- One repetition with the raw bit streams on `U` fixed. It returns the usual
sample table together with the product of the factors at the marked pairs. -/
noncomputable def conditionedAtomRun (G : CNFGrammar T N) (n nr : ℕ)
    (D : RootMomentCell N → Finset (List T)) (U : Set (RootMomentCell N))
    (fixed : RootMomentCell N → ℕ → Bool) : PMF (Pseudocode.Samples T N × ℝ≥0∞) :=
  (rootMomentCells G n).foldlM (atomStep G n nr D U fixed) (fun _ _ _ => ∅, 1)

private theorem conditioned_fold_product (G : CNFGrammar T N) (n nr : ℕ) (hn : 0 < n)
    (D : RootMomentCell N → Finset (List T)) (U : Set (RootMomentCell N))
    (disjoint : ∀ q ∈ U, D q = ∅) (fixed : RootMomentCell N → ℕ → Bool)
    (qs : List (RootMomentCell N)) (x : Pseudocode.Samples T N × ℝ≥0∞)
    (hv : rootMomentValidTable G x.1) :
    rootMomentE (qs.foldlM (atomStep G n nr D U fixed) x) Prod.snd = x.2 := by
  classical
  induction qs generalizing x with
  | nil => exact rootMoment_expect_pure _ _
  | cons q qs ih =>
    change rootMomentE ((atomStep G n nr D U fixed x q).bind _) _ = _
    rw [rootMoment_E_bind, atomStep, rootMoment_expect_map]
    let μ := conditionedSample G n nr U fixed x.1 q
    calc
      _ = rootMomentE μ (fun S => stateAtomProduct G q (D q) x.1 S * x.2) := by
        apply rootMoment_E_congr_support
        intro S hS
        apply ih
        have hsupp : S ∈ (Pseudocode.sampleState G n nr x.1 q.1 q.2.1 q.2.2).support := by
          by_cases hu : q ∈ U
          · have he : S = sampleStateFromBits G n nr q x.1 (fixed q) := by
              simpa [μ, conditionedSample, hu] using hS
            exact he ▸ (sampleStateFromBits_support G n nr q x.1 (fixed q))
          · simpa [μ, conditionedSample, hu] using hS
        have hs := rootMoment_sampleState_valid G n nr x.1 hv q.1 q.2.1 q.2.2 S hsupp
        obtain ⟨A, a, ℓ⟩ := q
        intro B b m
        by_cases he : B = A ∧ b = a ∧ m = ℓ
        · obtain ⟨rfl, rfl, rfl⟩ := he
          simpa [rootMomentPut] using hs
        · simpa [rootMomentPut, he] using hv B b m
      _ = x.2 := by
        rw [rootMoment_E_mul_const]
        suffices h : rootMomentE μ (stateAtomProduct G q (D q) x.1) = 1 by rw [h, one_mul]
        by_cases hu : q ∈ U
        · rw [disjoint q hu]
          exact rootMoment_E_const_on_support _ _ _ (fun S _ => stateAtomProduct_empty G q x.1 S)
        · simpa [μ, conditionedSample, hu] using
            stateAtomProduct_expectation G n nr hn q (D q) x.1 hv

/-- The product of normalized factors has mean one for every assignment of
infinite bit streams to disjoint states, including later states in the schedule. -/
theorem atomProduct_given_fixed_states (G : CNFGrammar T N) (n nr : ℕ) (hn : 0 < n)
    (D : RootMomentCell N → Finset (List T)) (U : Set (RootMomentCell N))
    (disjoint : ∀ q ∈ U, D q = ∅) (fixed : RootMomentCell N → ℕ → Bool) :
    rootMomentE (conditionedAtomRun G n nr D U fixed) Prod.snd = 1 := by
  apply conditioned_fold_product G n nr hn D U disjoint fixed
  intro A a ℓ
  simp [rootMomentValidSample]

open Classical in
/-- Independent fair bit windows for exactly the scheduled states in `U`. All
other entries are empty. The whole family is drawn before the run. -/
noncomputable def observedStateBits (B : ℕ) (U : Set (RootMomentCell N)) :
    List (RootMomentCell N) → PMF (RootMomentCell N → List Bool)
  | [] => PMF.pure (fun _ => [])
  | q :: qs => if q ∈ U then
      (observedStateBits B U qs).bind fun tail =>
        (iidList Run.fairBit B).map (Function.update tail q)
    else observedStateBits B U qs

private def fromWindows (tapes : RootMomentCell N → List Bool) (q : RootMomentCell N) :=
  FairBitTree.bitAt (tapes q)

/-- The joint experiment records the observed bits, the final sample table, and
the product of normalized factors. -/
noncomputable def atomHistoryLaw (G : CNFGrammar T N) (n nr B : ℕ)
    (D : RootMomentCell N → Finset (List T)) (U : Set (RootMomentCell N)) :=
  (observedStateBits B U (rootMomentCells G n)).bind fun tapes =>
    (conditionedAtomRun G n nr D U (fromWindows tapes)).map (fun x => (tapes, x))

private noncomputable def tableReplay (G : CNFGrammar T N) (n nr : ℕ)
    (U : Set (RootMomentCell N)) (tapes : RootMomentCell N → List Bool) :
    List (RootMomentCell N) → Pseudocode.Samples T N → PMF (Pseudocode.Samples T N)
  | [], smp => PMF.pure smp
  | q :: qs, smp =>
    (conditionedSample G n nr U (fromWindows tapes) smp q).bind fun S =>
      tableReplay G n nr U tapes qs (rootMomentPut q.1 q.2.1 q.2.2 smp S)

private theorem atomFold_projection (G : CNFGrammar T N) (n nr : ℕ)
    (D : RootMomentCell N → Finset (List T)) (U : Set (RootMomentCell N))
    (tapes : RootMomentCell N → List Bool)
    (qs : List (RootMomentCell N)) (x : Pseudocode.Samples T N × ℝ≥0∞) :
    (qs.foldlM (atomStep G n nr D U (fromWindows tapes)) x).map Prod.fst =
      tableReplay G n nr U tapes qs x.1 := by
  induction qs generalizing x with
  | nil => exact PMF.pure_map _ _
  | cons q qs ih =>
    change ((atomStep G n nr D U _ x q).bind _).map Prod.fst = _
    rw [PMF.map_bind, atomStep, PMF.bind_map]
    apply congrArg (PMF.bind _)
    funext S
    exact ih _

private theorem tableReplay_congr (G : CNFGrammar T N) (n nr : ℕ)
    (U : Set (RootMomentCell N)) (f g : RootMomentCell N → List Bool)
    (qs : List (RootMomentCell N)) (h : ∀ q ∈ qs, f q = g q) (smp : Pseudocode.Samples T N) :
    tableReplay G n nr U f qs smp = tableReplay G n nr U g qs smp := by
  induction qs generalizing smp with
  | nil => rfl
  | cons q qs ih =>
    rw [tableReplay, tableReplay]
    have head : conditionedSample G n nr U (fromWindows f) smp q =
        conditionedSample G n nr U (fromWindows g) smp q := by
      simp only [conditionedSample, fromWindows, h q List.mem_cons_self]
    rw [head]
    congr 1
    funext S
    exact ih (fun k hk => h k (List.mem_cons_of_mem _ hk)) _

private theorem replay_fair (G : CNFGrammar T N) (n nr B : ℕ) (U : Set (RootMomentCell N))
    (qs : List (RootMomentCell N)) (hn : qs.Nodup) (smp : Pseudocode.Samples T N)
    (window : stateBitWindow G n nr qs smp B) :
    ((observedStateBits B U qs).bind fun f => tableReplay G n nr U f qs smp) =
      qs.foldlM (fun smp q => rootMomentStep G n nr q.1 q.2.1 q.2.2 smp) smp := by
  classical
  induction qs generalizing smp with
  | nil => exact PMF.pure_bind _ _
  | cons q qs ih =>
    obtain ⟨hnot, hn⟩ := List.nodup_cons.mp hn
    let rest := observedStateBits B U qs
    let μ := Pseudocode.sampleState G n nr smp q.1 q.2.1 q.2.2
    let put := rootMomentPut q.1 q.2.1 q.2.2 smp
    let cont (f : RootMomentCell N → List Bool) (S : Pseudocode.Sample T) :=
      tableReplay G n nr U f qs (put S)
    have factor : ((observedStateBits B U (q :: qs)).bind
        fun f => tableReplay G n nr U f (q :: qs) smp) =
        rest.bind (fun f => μ.bind (cont f)) := by
      by_cases hu : q ∈ U
      · simp only [observedStateBits, ite_eq_left hu, PMF.bind_bind, PMF.bind_map]
        apply congrArg (PMF.bind rest)
        funext f
        let run (z : List Bool) := sampleStateFromBits G n nr q smp (FairBitTree.bitAt z)
        have resolve (z : List Bool) :
            tableReplay G n nr U (Function.update f q z) (q :: qs) smp = cont f (run z) := by
          simp only [tableReplay, conditionedSample, ite_eq_left hu, fromWindows,
            Function.update_self, PMF.pure_bind]
          exact tableReplay_congr G n nr U _ _ qs (fun k hk =>
            Function.update_of_ne (show k ≠ q from fun h => hnot (h ▸ hk)) _ _) _
        change ((iidList Run.fairBit B).bind ((fun tapes => tableReplay G n nr U tapes (q :: qs) smp) ∘ Function.update f q)) = _
        simp only [Function.comp_def, resolve]
        rw [show μ = (iidList Run.fairBit B).map run from
          (sampleStateFromBits_fair G n nr q smp B window.1).symm, PMF.bind_map]
        rfl
      · simp only [observedStateBits, ite_eq_right hu, tableReplay, conditionedSample]
        rfl
    rw [factor, PMF.bind_comm rest μ]
    change (μ.bind _) = ((μ.map put).bind _)
    rw [PMF.bind_map]
    apply TapeRows.bind_congr_support
    intro S hS
    exact ih hn (put S) (window.2 S hS)

/-- A sufficiently long fair window at every observed state recovers the original
sample marginal in the joint law, including when a sampler uses a table
produced at earlier states. -/
theorem atomHistoryLaw_sample_law (G : CNFGrammar T N) (n nr B : ℕ)
    (D : RootMomentCell N → Finset (List T)) (U : Set (RootMomentCell N))
    (window : stateBitWindow G n nr (rootMomentCells G n) (fun _ _ _ => ∅) B) :
    (atomHistoryLaw G n nr B D U).map (fun x => x.2.1) = Pseudocode.repetition G n nr := by
  rw [atomHistoryLaw, PMF.map_bind, rootMoment_repetition_schedule]
  simp only [PMF.map_comp, Function.comp_def, conditionedAtomRun]
  change ((observedStateBits B U (rootMomentCells G n)).bind fun f =>
    ((rootMomentCells G n).foldlM (atomStep G n nr D U (fromWindows f)) _).map Prod.fst) = _
  simp_rw [atomFold_projection]
  apply replay_fair _ _ _ _ _ _ _ _ window
  exact (rootMoment_cells_ordered G n).imp (fun h => h.1)

/-- Testing the product against any function of the recorded bits gives the
same expectation as testing the constant one. Taking an event's indicator
gives the conditional-mean identity on that event. -/
theorem atomHistoryLaw_conditional_mean (G : CNFGrammar T N) (n nr B : ℕ) (hn : 0 < n)
    (D : RootMomentCell N → Finset (List T)) (U : Set (RootMomentCell N))
    (disjoint : ∀ q ∈ U, D q = ∅) (observe : (RootMomentCell N → List Bool) → ℝ≥0∞) :
    let law := atomHistoryLaw G n nr B D U
    rootMomentE law (fun x => x.2.2 * observe x.1) = rootMomentE law (fun x => observe x.1) := by
  dsimp only
  rw [atomHistoryLaw, rootMoment_E_bind, rootMoment_E_bind]
  apply rootMoment_E_congr_support
  intro tapes _
  rw [rootMoment_expect_map, rootMoment_expect_map]
  change rootMomentE (conditionedAtomRun G n nr D U (fromWindows tapes))
    (fun x => x.2 * observe tapes) = _
  rw [rootMoment_E_mul_const, atomProduct_given_fixed_states G n nr hn D U disjoint, one_mul]
  exact (rootMoment_E_const_on_support _ _ _ (fun _ _ => rfl)).symm

/-- Unbiased atoms (`lem:unbiased-atoms-new`). For each family of distinct
word–state pairs the product of their factors has conditional mean one given
the raw bits at arbitrary disjoint states. The first component exhibits the
joint law with the uninterrupted repetition as its sample marginal. The
remaining components give the word mean and count mean at every interval. -/
theorem unbiased_atoms (G : CNFGrammar T N) (n nr : ℕ) (hn : 0 < n)
    (D : RootMomentCell N → Finset (List T)) (U : Set (RootMomentCell N))
    (disjoint : ∀ q ∈ U, D q = ∅) :
    (∃ B₀ : ℕ, ∀ B ≥ B₀, let law := atomHistoryLaw G n nr B D U
      law.map (fun x => x.2.1) = Pseudocode.repetition G n nr ∧
      ∀ observe : (RootMomentCell N → List Bool) → ℝ≥0∞,
        rootMomentE law (fun x => x.2.2 * observe x.1) = rootMomentE law (fun x => observe x.1)) ∧
    (∀ (A : N) (I : PaperInterval n) (w : List T), w ∈ Pseudocode.lang G A I.length →
      rootMomentE (Pseudocode.repetition G n nr)
        (fun smp => rootMomentWordWeight (smp A I.offset I.length) w) = 1) ∧
    (∀ (A : N) (I : PaperInterval n),
      rootMomentE (Pseudocode.repetition G n nr)
        (fun smp => (stateCount smp A I.offset I.length : ℝ≥0∞)) =
        ((Pseudocode.lang G A I.length).card : ℝ≥0∞)) := by
  obtain ⟨B₀, hB₀⟩ := exists_stateBitWindow G n nr (rootMomentCells G n) (fun _ _ _ => ∅)
  refine ⟨⟨B₀, fun B hB => ⟨atomHistoryLaw_sample_law G n nr B D U
    (stateBitWindow_mono G n nr _ _ hB hB₀), atomHistoryLaw_conditional_mean G n nr B hn D U disjoint⟩⟩,
    ?_, ?_⟩
  · intro A I w hw
    have h : 0 < I.length ∧ I.offset + I.length ≤ n := (PaperInterval.coordinates I).property
    exact rootMoment_repetition_atom_one G n nr I.length A I.offset w h.1 h.2 hw
  · intro A I
    have h : 0 < I.length ∧ I.offset + I.length ≤ n := (PaperInterval.coordinates I).property
    exact stateCount_expectation G n nr A I.offset I.length h.1 h.2

end CFG.Analysis
