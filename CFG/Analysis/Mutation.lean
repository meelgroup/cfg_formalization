import CFG.Analysis.Accuracy

namespace CFG.Analysis.WordDerivation

open scoped BigOperators

variable {T N : Type} [Fintype T] [DecidableEq T] [DecidableEq N]

noncomputable def wordsWithMarkedParse (G : CNFGrammar T N) (A : N) (a ℓ : ℕ)
    (marks : Finset (Node T N)) : Finset (List T) := by
  classical
  exact (Pseudocode.lang G A ℓ).filter fun w =>
    ∃ t : WordDerivation G A w, ∀ x ∈ marks, x ∈ t.nodes G a

theorem wordsWithMarkedParse_card_le (G : CNFGrammar T N) {A : N} {w : List T}
    (t : WordDerivation G A w) (a : ℕ) (marks : Finset (Node T N))
    (hmarks : marks ∈ intervalAntichains (t.nodes G a).toFinset) :
    (wordsWithMarkedParse G A a w.length marks).card ≤
      (Pseudocode.lang G A w.length).card /
        ∏ x ∈ marks, (Pseudocode.lang G x.head x.word.length).card := by
  classical
  obtain ⟨hsub, hdisjoint⟩ := mem_intervalAntichains.mp hmarks
  have hpos : 0 < ∏ x ∈ marks, (Pseudocode.lang G x.head x.word.length).card := by
    apply Finset.prod_pos
    intro x hx
    exact Finset.card_pos.mpr ⟨x.word, nodes_language G t a x (List.mem_toFinset.mp (hsub hx))⟩
  apply (Nat.le_div_iff_mul_le hpos).mpr
  unfold wordsWithMarkedParse
  exact mutation_card_mul_le G A a w.length _ marks (Finset.filter_subset _ _) hdisjoint
    (fun _ hw => (Finset.mem_filter.mp hw).2)

end CFG.Analysis.WordDerivation
