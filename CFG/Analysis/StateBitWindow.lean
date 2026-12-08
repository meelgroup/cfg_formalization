import CFG.Analysis.StateBits

/-! # A uniform fair-bit window for an uninterrupted repetition

A finite schedule and finitely branching state samplers give a single tape length
that suffices for every reachable history. Choosing this length before sampling
allows the same independent tape distribution at each revealed state. -/

namespace CFG.Analysis

variable {T N : Type} [Fintype T] [Fintype N] [DecidableEq T] [DecidableEq N]

/-- Every state visited from this table reads at most `B` bits of its local tape. -/
def stateBitWindow (G : CNFGrammar T N) (n nr : ℕ) :
    List (RootMomentCell N) → Pseudocode.Samples T N → ℕ → Prop
  | [], _, _ => True
  | q :: qs, smp, B =>
      (stateSamplingTree G n nr q smp).depth ≤ B ∧
        ∀ S ∈ (Pseudocode.sampleState G n nr smp q.1 q.2.1 q.2.2).support,
          stateBitWindow G n nr qs (rootMomentPut q.1 q.2.1 q.2.2 smp S) B

/-- A longer window still covers every state visited in the remaining schedule. -/
theorem stateBitWindow_mono (G : CNFGrammar T N) (n nr : ℕ)
    (qs : List (RootMomentCell N)) (smp : Pseudocode.Samples T N) {B C : ℕ}
    (hBC : B ≤ C) (h : stateBitWindow G n nr qs smp B) : stateBitWindow G n nr qs smp C := by
  induction qs generalizing smp with
  | nil => trivial
  | cons q qs ih => exact ⟨h.1.trans hBC, fun S hS => ih _ (h.2 S hS)⟩

/-- The tape length can be chosen before the first draw, independently of every outcome. -/
theorem exists_stateBitWindow (G : CNFGrammar T N) (n nr : ℕ)
    (qs : List (RootMomentCell N)) (smp : Pseudocode.Samples T N) :
    ∃ B, stateBitWindow G n nr qs smp B := by
  classical
  induction qs generalizing smp with
  | nil => exact ⟨0, trivial⟩
  | cons q qs ih =>
    let tree := stateSamplingTree G n nr q smp
    have hfinite : (Pseudocode.sampleState G n nr smp q.1 q.2.1 q.2.2).support.Finite := by
      rw [← stateSamplingTree_law G n nr q smp]
      exact tree.support_finite
    choose bound hbound using fun S => ih (rootMomentPut q.1 q.2.1 q.2.2 smp S)
    let next := hfinite.toFinset
    refine ⟨max tree.depth (next.sup bound), Nat.le_max_left _ _, fun S hS => ?_⟩
    have hS' : S ∈ next := hfinite.mem_toFinset.mpr hS
    exact stateBitWindow_mono G n nr qs _ ((Finset.le_sup hS').trans (Nat.le_max_right _ _))
      (hbound S)

end CFG.Analysis
