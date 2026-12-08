import CFG.Analysis.FairBitTree

/-! # The random bits assigned to one state

The uninterrupted sampler has a finite decision tree at each incoming sample table.
Fixing a state's bit stream chooses a deterministic path through this tree. Reading
independent fair bits implements the terminal trials, scale selection and fresh
retention trials of `Pseudocode.sampleState`.
-/

namespace CFG.Analysis

open Pseudocode

namespace FairBitTree

/-- Read up to `m` bits, returning true when they are all zero. -/
private def zeros : ℕ → FairBitTree Bool
  | 0 => pure true
  | m + 1 => .read (zeros m) (pure false)

/-- The first retained grid stage, reading bits until a one or the bottom stage. -/
private def stage : ℕ → FairBitTree ℕ
  | 0 => pure 0
  | m + 1 => .read (stage m) (pure (m + 1))

private theorem law_zeros (m : ℕ) : (zeros m).law = Pseudocode.allZeros m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (Run.fairBit.bind fun b => if b then _ else (zeros m).law) = _
    rw [ih]
    rfl

private theorem law_stage (m : ℕ) : (stage m).law = Pseudocode.firstStage m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (Run.fairBit.bind fun b => if b then _ else (stage m).law) = _
    rw [ih]
    rfl

private theorem law_fold {ι σ : Type} (step : σ → ι → FairBitTree σ) (l : List ι) (z : σ) :
    (l.foldlM step z).law = l.foldlM (fun acc i => (step acc i).law) z := by
  induction l generalizing z with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldlM_cons, law_bind, ih]
    rfl

/-- Store the results of the individual grid-stage trials in the bucket assignment. -/
private noncomputable def stages {ι : Type} [DecidableEq ι] (s : Finset ι) (cap : ι → ℕ) :
    FairBitTree (ι → ℕ) :=
  s.toList.foldlM (fun f i => do
    let j ← stage (cap i)
    pure (Function.update f i j)) (fun _ => 0)

private theorem law_stages {ι : Type} [DecidableEq ι] (s : Finset ι) (cap : ι → ℕ) :
    (stages s cap).law = Pseudocode.drawEach s (fun i => Pseudocode.firstStage (cap i)) 0 := by
  simp only [stages, law_fold, law_bind, law_stage, law_pure, Pseudocode.drawEach]
  rfl

/-- Perform each fresh retention trial, collecting the retained elements. -/
private noncomputable def retained {ι : Type} [DecidableEq ι] (s : Finset ι) (exponent : ι → ℕ) :
    FairBitTree (Finset ι) :=
  s.toList.foldlM (fun acc i => do
    let b ← zeros (exponent i)
    pure (if b then insert i acc else acc)) ∅

private theorem law_retained {ι : Type} [DecidableEq ι] (s : Finset ι) (exponent : ι → ℕ) :
    (retained s exponent).law = Pseudocode.keepEach s (fun i => Pseudocode.allZeros (exponent i)) := by
  simp only [retained, law_fold, law_bind, law_zeros, law_pure, Pseudocode.keepEach]
  rfl

end FairBitTree

variable {T N : Type} [Fintype T] [Fintype N] [DecidableEq T] [DecidableEq N]

open Classical in
/-- At one state the algorithm first samples a scale, then tests the available
occurrences at that scale. At a terminal state it tests the terminal words directly. -/
noncomputable def stateSamplingTree (G : CNFGrammar T N) (n nr : ℕ) (q : RootMomentCell N)
    (smp : Samples T N) : FairBitTree (Sample T) :=
  let (A, a, ℓ) := q
  if ℓ = 1 then do
    let e := terminalExp G n A
    let kept ← FairBitTree.retained (lang G A 1) (fun _ => e)
    pure (kept.image fun w => (w, e))
  else do
    let occ := occurrences G smp A a ℓ
    let J ← FairBitTree.stages occ (stageCap T n ℓ)
    let j := scanScale (jmax T ℓ) (4 * kappa n ℓ * cbar G A ℓ)
      (fun k => ∑ o ∈ occ.filter (fun o => J o = k), scanCharge G n nr A ℓ o)
    let kept ← FairBitTree.retained occ (fun o => retainExp T n ℓ o j)
    pure ((kept.filter (fun o => Canonical G A ℓ o.e o.word)).image
      (fun o => (o.word, storeExp T n ℓ o j)))

/-- Drawing the state's bits fairly gives exactly the original pseudocode law. -/
theorem stateSamplingTree_law (G : CNFGrammar T N) (n nr : ℕ) (q : RootMomentCell N)
    (smp : Samples T N) :
    (stateSamplingTree G n nr q smp).law = sampleState G n nr smp q.1 q.2.1 q.2.2 := by
  classical
  have bind_eq {α β : Type} (p : PMF α) (f : α → PMF β) : (p >>= f) = p.bind f := rfl
  have pure_eq {α : Type} (x : α) : (pure x : PMF α) = PMF.pure x := rfl
  obtain ⟨A, a, ℓ⟩ := q
  by_cases h : ℓ = 1
  · simp only [stateSamplingTree, sampleState, h, ↓reduceIte, terminalSample,
      FairBitTree.law_bind, FairBitTree.law_pure, FairBitTree.law_retained]
    rfl
  · simp only [stateSamplingTree, sampleState, h, ↓reduceIte, chooseScale, sampleInternal,
      FairBitTree.law_bind, FairBitTree.law_pure, FairBitTree.law_stages, FairBitTree.law_retained,
      bind_eq, pure_eq, PMF.bind_bind, PMF.pure_bind]

/-- The state's output when its preassigned bit stream is fixed. -/
noncomputable def sampleStateFromBits (G : CNFGrammar T N) (n nr : ℕ) (q : RootMomentCell N)
    (smp : Samples T N) (bits : ℕ → Bool) : Sample T :=
  (stateSamplingTree G n nr q smp).eval bits

/-- Preassigning a sufficiently long sequence of independent fair bits recovers
the state sampler exactly, even though the state can use a variable number of bits. -/
theorem sampleStateFromBits_fair (G : CNFGrammar T N) (n nr : ℕ) (q : RootMomentCell N)
    (smp : Samples T N) (m : ℕ) (hm : (stateSamplingTree G n nr q smp).depth ≤ m) :
    (iidList Run.fairBit m).map (fun bits =>
      sampleStateFromBits G n nr q smp (FairBitTree.bitAt bits)) =
      sampleState G n nr smp q.1 q.2.1 q.2.2 :=
  ((stateSamplingTree G n nr q smp).eval_iidList m hm).trans (stateSamplingTree_law G n nr q smp)

/-- Every fixed stream produces a supported outcome, including when the incoming
table itself depends on earlier states. -/
theorem sampleStateFromBits_support (G : CNFGrammar T N) (n nr : ℕ) (q : RootMomentCell N)
    (smp : Samples T N) (bits : ℕ → Bool) :
    sampleStateFromBits G n nr q smp bits ∈ (sampleState G n nr smp q.1 q.2.1 q.2.2).support := by
  rw [← stateSamplingTree_law]
  exact FairBitTree.eval_mem_support _ _

end CFG.Analysis
