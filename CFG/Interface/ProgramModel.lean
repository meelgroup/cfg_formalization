import CFG.Model.Program
import CFG.Interface.Pseudocode
import CFG.Interface.Encoding
import CFG.Model.Prior
import CFG.Model.Prelude
import CFG.Model.Operations
import CFG.Model.Run
import Arlib.Computation.Charged
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# The program and the model are the same algorithm

`CFG.Model.Program` is what the paper's claims are about: a charged
computation whose state is sealed and whose cost is an operator applied to it.
`CFG.Interface.Pseudocode` is the same algorithm as mathematics for the
answer/output object the correctness theorem measures. Time and space stay over
`CFG.Model.Program`; this file is only the transport for correctness.

It is a ladder. Each theorem below is proved from the ones above it, and
`cfgLaw_val_eq_countCFGLaw` is the top: it is the one lemma the analysis rewrites
through, and the only one anything outside this file should need.

Every rung is proved here. The supporting lemmas sit in three namespaces:
`TapeRows` (the fair-bit tape of `m+1` rows is an independent draw of `m` rows and one
more row), `CoreRows` (the coins and the core index reach a core only through `drawBit`),
and `ProdDP` (CNF derivation splitting and the invariant of the productivity DP).
-/

set_option autoImplicit false

namespace CFG

namespace ProdDP

open ContextFreeGrammar

open ContextFreeGrammar

variable {T : Type} {g : ContextFreeGrammar T}

/-- INTERNAL: a derivation from `p ++ q` splits into derivations from `p` and from `q` (Mathlib lacks this). -/
theorem derives_append_split {u w : List (Symbol T g.NT)} (h : g.Derives u w) :
    ∀ p q, u = p ++ q → ∃ w₁ w₂, w = w₁ ++ w₂ ∧ g.Derives p w₁ ∧ g.Derives q w₂ := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro p q hpq; exact ⟨p, q, hpq, .refl _, .refl _⟩
  | head hprod _ ih =>
    rename_i u u'
    intro p q hpq
    obtain ⟨r, hr, hrw⟩ := hprod
    obtain ⟨a, b, rfl, rfl⟩ := hrw.exists_parts
    rw [List.append_assoc, eq_comm, List.append_eq_append_iff] at hpq
    rcases hpq with ⟨a', rfl, hq⟩ | ⟨c', rfl, hc⟩
    · -- the rewrite is inside `q`
      obtain ⟨w₁, w₂, rfl, h1, h2⟩ := ih p (a' ++ r.output ++ b) (by simp [List.append_assoc])
      refine ⟨w₁, w₂, rfl, h1, ?_⟩
      refine Relation.ReflTransGen.head ⟨r, hr, ?_⟩ h2
      rw [hq, ← List.append_assoc]
      exact ContextFreeRule.rewrites_of_exists_parts r a' b
    · cases c' with
      | nil =>
        simp only [List.nil_append, List.singleton_append] at hc
        obtain ⟨w₁, w₂, rfl, h1, h2⟩ := ih (a ++ []) (r.output ++ b) (by simp)
        refine ⟨w₁, w₂, rfl, h1, ?_⟩
        refine Relation.ReflTransGen.head ⟨r, hr, ?_⟩ h2
        rw [← hc]
        simpa using ContextFreeRule.rewrites_of_exists_parts r [] b
      | cons x c'' =>
        simp only [List.cons_append, List.cons.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        obtain ⟨w₁, w₂, rfl, h1, h2⟩ := ih (a ++ r.output ++ c'') q (by simp [List.append_assoc])
        refine ⟨w₁, w₂, rfl, ?_, h2⟩
        refine Relation.ReflTransGen.head ⟨r, hr, ?_⟩ h1
        simpa [List.append_assoc] using ContextFreeRule.rewrites_of_exists_parts r a c''

/-- INTERNAL: a string of terminals derives only itself. -/
theorem derives_terminals {w : List T} {v : List (Symbol T g.NT)}
    (h : g.Derives (w.map Symbol.terminal) v) : v = w.map Symbol.terminal := by
  rcases h.eq_or_head with h | ⟨u, hu, -⟩
  · exact h.symm
  · obtain ⟨r, -, hmem⟩ := hu.exists_nonterminal_input_mem
    simp at hmem


section CNF
variable {N : Type} [DecidableEq T] [DecidableEq N]

/-- INTERNAL: the Mathlib rules of `G.toCFG` are the images of `G.rules`. -/
theorem mem_toCFG_rules (G : CNFGrammar T N) (r : ContextFreeRule T N) :
    r ∈ G.toCFG.rules ↔ ∃ cr ∈ G.rules, cr.toCFRule = r := by
  unfold CNFGrammar.toCFG
  exact List.mem_toFinset.trans List.mem_map

/-- INTERNAL: a CNF rewriting step never shortens the string. -/
theorem produces_length (G : CNFGrammar T N) {u v : List (Symbol T N)}
    (h : G.toCFG.Produces u v) : u.length ≤ v.length := by
  obtain ⟨r, hr, hrw⟩ := h
  obtain ⟨a, b, rfl, rfl⟩ := hrw.exists_parts
  obtain ⟨cr, -, rfl⟩ := (mem_toCFG_rules G r).1 hr
  have key : ∀ {α : Type} (a b out : List α) (x : α), 1 ≤ out.length →
      (a ++ [x] ++ b).length ≤ (a ++ out ++ b).length := by
    intro α a b out x h; simp only [List.length_append, List.length_singleton]; omega
  exact key _ _ _ _ (by cases cr <;> simp [CNFRule.toCFRule])

/-- INTERNAL: CNF derivations never shorten the string. -/
theorem derives_length (G : CNFGrammar T N) {u v : List (Symbol T N)}
    (h : G.toCFG.Derives u v) : u.length ≤ v.length := by
  induction h with
  | refl => exact le_rfl
  | tail _ hp ih => exact ih.trans (produces_length G hp)

/-- INTERNAL: a nonterminal derives only nonempty words (CNF has no ε-rules). -/
theorem derives_length_pos {G : CNFGrammar T N} {A : N} {w : List T}
    (h : Pseudocode.Derives G A w) : 1 ≤ w.length := by
  have := derives_length G h
  erw [List.length_singleton, List.length_map] at this
  exact this

/-- INTERNAL: CNF derivations are a terminal rule, or a binary rule with derivations of the two halves. -/
theorem derives_iff (G : CNFGrammar T N) (A : N) (w : List T) :
    Pseudocode.Derives G A w ↔
      (∃ a, w = [a] ∧ CNFRule.leaf A a ∈ G.rules) ∨
      (∃ B C w₁ w₂, CNFRule.binary A B C ∈ G.rules ∧ w = w₁ ++ w₂ ∧
        Pseudocode.Derives G B w₁ ∧ Pseudocode.Derives G C w₂) := by
  constructor
  · intro h
    unfold Pseudocode.Derives at h
    rcases h.eq_or_head with h | ⟨u, hu, hd⟩
    · cases w with
      | nil => simp at h
      | cons x l => simp at h
    · obtain ⟨r, hr, hrw⟩ := hu
      obtain ⟨a, b, hab, rfl⟩ := hrw.exists_parts
      have ha : a = [] := by
        cases a with
        | nil => rfl
        | cons x l => simp at hab
      subst ha
      have hb : b = [] ∧ A = r.input := by
        simp only [List.nil_append, List.singleton_append, List.cons.injEq] at hab
        exact ⟨hab.2.symm, Symbol.nonterminal.inj hab.1⟩
      obtain ⟨rfl, hA⟩ := hb
      obtain ⟨cr, hcr, rfl⟩ := (mem_toCFG_rules G r).1 hr
      cases cr with
      | leaf A' x =>
        simp only [CNFRule.toCFRule] at hA hd
        subst hA
        have := derives_terminals (w := [x]) hd
        refine Or.inl ⟨x, ?_, hcr⟩
        have hinj := List.map_injective_iff.2 (fun a b h => Symbol.terminal.inj h) this
        exact hinj
      | binary A' B C =>
        simp only [CNFRule.toCFRule] at hA hd
        subst hA
        obtain ⟨v₁, v₂, hv, h1, h2⟩ := derives_append_split hd
          [Symbol.nonterminal B] [Symbol.nonterminal C] rfl
        rw [List.map_eq_append_iff] at hv
        obtain ⟨w₁, w₂, rfl, rfl, rfl⟩ := hv
        exact Or.inr ⟨B, C, w₁, w₂, hcr, rfl, h1, h2⟩
  · rintro (⟨a, rfl, ha⟩ | ⟨B, C, w₁, w₂, hr, rfl, h1, h2⟩)
    · refine Relation.ReflTransGen.single ⟨(CNFRule.leaf A a).toCFRule,
        (mem_toCFG_rules G _).2 ⟨_, ha, rfl⟩, ?_⟩
      exact ContextFreeRule.Rewrites.input_output
    · refine Relation.ReflTransGen.head ⟨(CNFRule.binary A B C).toCFRule,
        (mem_toCFG_rules G _).2 ⟨_, hr, rfl⟩, ContextFreeRule.Rewrites.input_output⟩ ?_
      simp only [CNFRule.toCFRule, List.map_append]
      have e1 := (h1 : G.toCFG.Derives _ _).append_right [Symbol.nonterminal C]
      have e2 := (h2 : G.toCFG.Derives _ _).append_left (w₁.map Symbol.terminal)
      exact e1.trans (by simpa using e2)

variable [Fintype T]

/-- INTERNAL: `productive G A ℓ` holds iff some word of length `ℓ` is derived from `A`. -/
theorem productive_iff_exists (G : CNFGrammar T N) (A : N) (ℓ : ℕ) :
    Pseudocode.productive G A ℓ ↔ ∃ w : List T, w.length = ℓ ∧ Pseudocode.Derives G A w := by
  classical
  unfold Pseudocode.productive Pseudocode.lang Pseudocode.words
  constructor
  · rintro ⟨w, hw⟩
    rw [Finset.mem_filter, Finset.mem_image] at hw
    obtain ⟨⟨f, -, rfl⟩, hd⟩ := hw
    exact ⟨_, List.length_ofFn, hd⟩
  · rintro ⟨w, rfl, hd⟩
    exact ⟨w, Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨w.get, Finset.mem_univ _, List.ofFn_get w⟩,
      hd⟩⟩

/-- INTERNAL: nothing is productive at length 0. -/
theorem not_productive_zero (G : CNFGrammar T N) (A : N) : ¬ Pseudocode.productive G A 0 := by
  rw [productive_iff_exists]
  rintro ⟨w, hw, hd⟩
  have := derives_length_pos hd
  omega

/-- INTERNAL: the generation condition the setup DP tests for rule `r` at length `ℓ`. -/
def genP (G : CNFGrammar T N) (ℓ : ℕ) : CNFRule T N → Prop
  | .leaf _ _ => ℓ = 1
  | .binary _ B C => ∃ k ∈ List.range' 1 (ℓ - 1),
      Pseudocode.productive G B k ∧ Pseudocode.productive G C (ℓ - k)

/-- INTERNAL: the productivity recurrence of `productive(G,n)`: some rule with head `A` generates at length `ℓ`. -/
theorem productive_iff_gen (G : CNFGrammar T N) (A : N) (ℓ : ℕ) :
    Pseudocode.productive G A ℓ ↔ ∃ r ∈ G.rules, r.head = A ∧ genP G ℓ r := by
  rw [productive_iff_exists]
  constructor
  · rintro ⟨w, rfl, hd⟩
    rcases (derives_iff G A w).1 hd with ⟨a, rfl, ha⟩ | ⟨B, C, w₁, w₂, hr, rfl, h1, h2⟩
    · exact ⟨_, ha, rfl, rfl⟩
    · refine ⟨_, hr, rfl, w₁.length, ?_, (productive_iff_exists G B _).2 ⟨w₁, rfl, h1⟩,
        (productive_iff_exists G C _).2 ⟨w₂, ?_, h2⟩⟩
      · have := derives_length_pos h1; have := derives_length_pos h2
        rw [List.mem_range'_1, List.length_append]; omega
      · rw [List.length_append]; omega
  · rintro ⟨r, hr, rfl, hg⟩
    cases r with
    | leaf A a =>
      simp only [genP] at hg
      subst hg
      exact ⟨[a], rfl, (derives_iff G A [a]).2 (Or.inl ⟨a, rfl, hr⟩)⟩
    | binary A B C =>
      obtain ⟨k, hk, hB, hC⟩ := hg
      rw [List.mem_range'_1] at hk
      obtain ⟨w₁, hl1, h1⟩ := (productive_iff_exists G B k).1 hB
      obtain ⟨w₂, hl2, h2⟩ := (productive_iff_exists G C _).1 hC
      refine ⟨w₁ ++ w₂, ?_, (derives_iff G A _).2 (Or.inr ⟨B, C, w₁, w₂, hr, rfl, h1, h2⟩)⟩
      rw [List.length_append]; omega

end CNF

section Fold
open Arlib.Computation

/-- INTERNAL: a fold whose steps preserve a projection preserves it. -/
theorem foldl_val_preserve {α β γ : Type} (f : β → α → Program.Prog β) (φ : β → γ)
    (h : ∀ b a, φ (f b a).val = φ b) (l : List α) (b : β) :
    φ (Charged.foldl f l b).val = φ b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih => rw [Charged.val_foldl_cons, ih, h]

end Fold

section DP
open Arlib.Computation
variable {N : Type} [Fintype T] [DecidableEq T] [DecidableEq N]

/-- INTERNAL: the bit the setup DP computes for rule `r` at length `ℓ` from table `t`. -/
def genB (t : Program.Tables T N) (ℓ : ℕ) : CNFRule T N → Bool
  | .leaf _ _ => decide (ℓ = 1)
  | .binary _ B C => (List.range' 1 (ℓ - 1)).any fun k => t.prod B k && t.prod C (ℓ - k)

/-- INTERNAL: the DP's generation bit is the generation condition, given correct entries below length `ℓ`. -/
theorem genB_iff (G : CNFGrammar T N) (t : Program.Tables T N) (ℓ : ℕ) (base : N → ℕ → Prop)
    (ht : ∀ B m, m ≠ ℓ → (t.prod B m = true ↔ base B m))
    (hbase : ∀ B m, m < ℓ → (base B m ↔ Pseudocode.productive G B m)) (r : CNFRule T N) :
    genB t ℓ r = true ↔ genP G ℓ r := by
  cases r with
  | leaf A a => simp [genB, genP]
  | binary A B C =>
    simp only [genB, genP, List.any_eq_true, Bool.and_eq_true]
    refine exists_congr fun k => and_congr_right fun hk => ?_
    rw [List.mem_range'_1] at hk
    rw [ht B k (by omega), ht C (ℓ - k) (by omega), hbase B k (by omega),
      hbase C (ℓ - k) (by omega)]

/-- INTERNAL: invariant of the rule loop of the setup DP at a fixed length `ℓ`. -/
theorem inner_fold (G : CNFGrammar T N) (ℓ : ℕ) (base : N → ℕ → Prop)
    (hbase : ∀ B m, m < ℓ → (base B m ↔ Pseudocode.productive G B m))
    (f : Program.Tables T N → CNFRule T N → Program.Prog (Program.Tables T N))
    (hf : ∀ t r B m, (f t r).val.prod B m =
      if B = r.head ∧ m = ℓ then (t.prod B m || genB t ℓ r) else t.prod B m) :
    ∀ (rs : List (CNFRule T N)) (t : Program.Tables T N) (X : N → Prop),
      (∀ B m, t.prod B m = true ↔ if m = ℓ then X B else base B m) →
      ∀ B m, ((Charged.foldl f rs t).val.prod B m = true ↔
        if m = ℓ then (X B ∨ ∃ r ∈ rs, r.head = B ∧ genP G ℓ r) else base B m) := by
  intro rs
  induction rs with
  | nil =>
    intro t X ht B m
    rw [Charged.val_foldl_nil, ht]
    split_ifs <;> simp
  | cons r rs ih =>
    intro t X ht B m
    rw [Charged.val_foldl_cons]
    have hg : genB t ℓ r = true ↔ genP G ℓ r :=
      genB_iff G t ℓ base (fun B m hm => by rw [ht, ite_eq_right_of_eq_false _ _ (eq_false hm)])
        hbase r
    have ht' : ∀ B m, (f t r).val.prod B m = true ↔
        if m = ℓ then (X B ∨ (r.head = B ∧ genP G ℓ r)) else base B m := by
      intro B m
      rw [hf]
      by_cases hm : m = ℓ
      · by_cases hB : B = r.head
        · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hB, hm⟩), Bool.or_eq_true, ht B m,
            ite_eq_left_of_eq_true _ _ (eq_true hm), hg, ite_eq_left_of_eq_true _ _ (eq_true hm)]
          simp [hB]
        · have hB' : ¬ (B = r.head ∧ m = ℓ) := fun h => hB h.1
          rw [ite_eq_right_of_eq_false _ _ (eq_false hB'), ht B m]
          simp [hm, Ne.symm hB]
      · have hB' : ¬ (B = r.head ∧ m = ℓ) := fun h => hm h.2
        rw [ite_eq_right_of_eq_false _ _ (eq_false hB'), ht B m]
        simp [hm]
    rw [ih _ _ ht' B m]
    split_ifs
    · simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, or_assoc]
    · exact Iff.rfl

/-- INTERNAL: invariant of the length loop of the setup DP. -/
theorem outer_fold (G : CNFGrammar T N)
    (step : Program.Tables T N → ℕ → Program.Prog (Program.Tables T N))
    (hstep : ∀ ℓ t, (∀ B m, t.prod B m = true ↔ m < ℓ ∧ Pseudocode.productive G B m) →
      ∀ B m, ((step t ℓ).val.prod B m = true ↔ m ≤ ℓ ∧ Pseudocode.productive G B m)) :
    ∀ cnt L (t : Program.Tables T N),
      (∀ B m, t.prod B m = true ↔ m ≤ L ∧ Pseudocode.productive G B m) →
      ∀ B m, ((Charged.foldl step (List.range' (L + 1) cnt) t).val.prod B m = true ↔
        m ≤ L + cnt ∧ Pseudocode.productive G B m) := by
  intro cnt
  induction cnt with
  | zero => intro L t ht B m; rw [List.range'_zero, Charged.val_foldl_nil, ht]; simp
  | succ cnt ih =>
    intro L t ht B m
    rw [List.range'_succ, Charged.val_foldl_cons]
    have h1 := hstep (L + 1) t (fun B m => by rw [ht]; constructor <;> rintro ⟨h, h'⟩ <;>
      exact ⟨by omega, h'⟩) 
    rw [ih (L + 1) _ h1 B m]
    constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨by omega, h'⟩

/-- INTERNAL: `outer_fold` from length 1. -/
theorem outer_fold_one (G : CNFGrammar T N)
    (step : Program.Tables T N → ℕ → Program.Prog (Program.Tables T N))
    (hstep : ∀ ℓ t, (∀ B m, t.prod B m = true ↔ m < ℓ ∧ Pseudocode.productive G B m) →
      ∀ B m, ((step t ℓ).val.prod B m = true ↔ m ≤ ℓ ∧ Pseudocode.productive G B m))
    (cnt : ℕ) (t : Program.Tables T N)
    (ht : ∀ B m, t.prod B m = true ↔ m ≤ 0 ∧ Pseudocode.productive G B m) (B : N) (m : ℕ) :
    (Charged.foldl step (List.range' 1 cnt) t).val.prod B m = true ↔
      m ≤ cnt ∧ Pseudocode.productive G B m := by
  simpa using outer_fold G step hstep cnt 0 t ht B m

/-- INTERNAL: one length step of the setup DP fills length `ℓ` correctly. -/
theorem step_spec (G : CNFGrammar T N) (ℓ : ℕ)
    (f : Program.Tables T N → CNFRule T N → Program.Prog (Program.Tables T N))
    (hf : ∀ t r B m, (f t r).val.prod B m =
      if B = r.head ∧ m = ℓ then (t.prod B m || genB t ℓ r) else t.prod B m)
    (t : Program.Tables T N)
    (ht : ∀ B m, t.prod B m = true ↔ m < ℓ ∧ Pseudocode.productive G B m) (B : N) (m : ℕ) :
    (Charged.foldl f G.rules t).val.prod B m = true ↔ m ≤ ℓ ∧ Pseudocode.productive G B m := by
  rw [inner_fold G ℓ (fun B m => m < ℓ ∧ Pseudocode.productive G B m)
    (fun B m hm => by simp [hm]) f hf G.rules t (fun B => ℓ < ℓ ∧ Pseudocode.productive G B ℓ)
    (fun B m => by rw [ht]; split_ifs with h <;> simp [h]) B m]
  split_ifs with hm
  · subst hm
    rw [productive_iff_gen]
    simp
  · constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨by omega, h'⟩

end DP

end ProdDP

/-- For lengths up to n, the productivity bit that the program's shared setup DP computes (`Program.setup`) equals the pseudocode's value `productive G A ℓ`, which is `L_ℓ(A) ≠ ∅`. The hypothesis `ℓ ≤ n` is needed because the DP tabulates only lengths 1..n. This is a helper rung, not the top rung. -/
theorem tables_prod_eq {T N : Type} [Fintype T] [Fintype N] [DecidableEq T] [DecidableEq N] (G : CFG.CNFGrammar T N) (n nr : ℕ) (A : N) (ℓ : ℕ) (hℓ : ℓ ≤ n) : (CFG.Program.setup G n nr).val.prod A ℓ = decide (CFG.Pseudocode.productive G A ℓ) := by
  unfold Program.setup
  simp only [Arlib.Computation.Charged.val_bind]
  rw [ProdDP.foldl_val_preserve (φ := Program.Tables.prod) _ (fun _ _ => rfl),
    ProdDP.foldl_val_preserve (φ := Program.Tables.prod) _
      (fun _ _ => ProdDP.foldl_val_preserve (φ := Program.Tables.prod) _ (fun _ _ => rfl) _ _),
    ProdDP.foldl_val_preserve (φ := Program.Tables.prod) _ (fun _ _ => rfl)]
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  refine (ProdDP.outer_fold_one G _ ?_ n _ ?_ A ℓ).trans ⟨And.right, fun h => ⟨hℓ, h⟩⟩
  · intro ℓ' t ht B m
    exact ProdDP.step_spec G ℓ' _ (fun t r B m => by cases r <;> rfl) t ht B m
  · intro B m
    rw [ProdDP.foldl_val_preserve (φ := Program.Tables.prod) _ (fun _ _ => rfl)]
    constructor
    · intro h; exact absurd h Bool.false_ne_true
    · rintro ⟨hm, hp⟩
      obtain rfl : m = 0 := by omega
      exact absurd hp (ProdDP.not_productive_zero G B)

/-- INTERNAL: sorting commutes with the monotone map `x ↦ x / n_r` (also when `n_r = 0`, where
the map is constant), because both sides are sorted permutations of one list. -/
theorem mergeSort_map_div (nr : ℕ) (xs : List ℕ) :
    (xs.map fun x : ℕ => (x : ℚ) / (nr : ℚ)).mergeSort (fun a b => decide (a ≤ b)) =
      (xs.mergeSort fun a b => decide (a ≤ b)).map fun x : ℕ => (x : ℚ) / (nr : ℚ) := by
  have hmono : ∀ a b : ℕ, a ≤ b → (a : ℚ) / nr ≤ (b : ℚ) / nr := fun a b h =>
    div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg nr)
  refine List.Perm.eq_of_pairwise' (r := fun a b : ℚ => a ≤ b) ?_ ?_ ?_
  · have := List.pairwise_mergeSort (le := fun a b : ℚ => decide (a ≤ b))
      (fun a b c h1 h2 => by simp at *; exact le_trans h1 h2)
      (fun a b => by simpa using le_total a b) (xs.map fun x : ℕ => (x : ℚ) / (nr : ℚ))
    simpa using this
  · have := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
      (fun a b c h1 h2 => by simp at *; exact le_trans h1 h2)
      (fun a b => by simpa using le_total a b) xs
    refine List.Pairwise.map (R := fun a b : ℕ => decide (a ≤ b) = true) _
      (fun a b h => hmono a b (by simpa using h)) this
  · exact ((List.mergeSort_perm _ _).trans
      ((List.mergeSort_perm xs _).map _).symm)

/-- The program takes the rank-((k+1)/2−1) numerator and divides it by n_r; the result equals the pseudocode median of the divided outputs. This holds because division by n_r is monotone and sorted lists of the same multiset are equal; when nr = 0 both sides are 0. -/
theorem selectRank_div_eq_median (words nr : ℕ) (xs : List ℕ) : ((CFG.Model.Operations.selectRank ((xs.length + 1) / 2 - 1) words xs).val : ℚ) / (nr : ℚ) = CFG.Pseudocode.median (xs.map fun x => (x : ℚ) / (nr : ℚ)) := by
  -- the statement casts `xs` through the list monad before dividing; that is the plain map
  have hco : (xs.map fun x => (x : ℚ) / (nr : ℚ)) = xs.map fun x : ℕ => (x : ℚ) / (nr : ℚ) := by
    induction xs with
    | nil => rfl
    | cons a l ih => simpa using ih
  rw [hco, Interface.val_selectRank, Pseudocode.median, mergeSort_map_div, List.length_map]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (xs.mergeSort fun a b => decide (a ≤ b))[(xs.length + 1) / 2 - 1]? <;> simp

namespace CoreRows

open Arlib.Computation
open CFG.Program

section
variable {T N : Type}

/-- INTERNAL: a draw depends only on whether its position is a head. -/
theorem drawBit_row (c c' : Coins (ℕ × ℕ)) (i j : ℕ)
    (h : ∀ k : ℕ, ((i, k) ∈ c.heads' ↔ (j, k) ∈ c'.heads')) (k : ℕ) :
    Model.Operations.drawBit c (i, k) = Model.Operations.drawBit c' (j, k) := by
  unfold Model.Operations.drawBit Coins.flip
  change (do Model.Operations.charge _; Charged.op _ (decide ((i, k) ∈ c.heads'))) =
    (do Model.Operations.charge _; Charged.op _ (decide ((j, k) ∈ c'.heads')))
  simp only [h k]

/-- INTERNAL: a bit trial of core `i` on `c` equals one of core `j` on `c'` when row `i` of `c` equals row `j` of `c'`. -/
theorem bitTrial_row (θ : ℕ) (c c' : Coins (ℕ × ℕ)) (i j : ℕ)
    (h : ∀ k : ℕ, ((i, k) ∈ c.heads' ↔ (j, k) ∈ c'.heads')) :
    bitTrial θ c i = bitTrial θ c' j := by
  funext st
  unfold bitTrial
  simp only [drawBit_row c c' i j h]

/-- INTERNAL: row-relabelling congruence for `zeroRun`. -/
theorem zeroRun_row (θ : ℕ) (c c' : Coins (ℕ × ℕ)) (i j : ℕ)
    (h : ∀ k : ℕ, ((i, k) ∈ c.heads' ↔ (j, k) ∈ c'.heads')) :
    zeroRun θ c i = zeroRun θ c' j := by
  funext m st
  unfold zeroRun
  rw [bitTrial_row θ c c' i j h]

/-- INTERNAL: row-relabelling congruence for `terminalSample`. -/
theorem terminalSample_row [DecidableEq T] (θ : ℕ) (tb : Tables T N) (c c' : Coins (ℕ × ℕ))
    (i j : ℕ) (h : ∀ k : ℕ, ((i, k) ∈ c.heads' ↔ (j, k) ∈ c'.heads')) :
    terminalSample θ tb c i = terminalSample θ tb c' j := by
  funext A st
  unfold terminalSample
  rw [zeroRun_row θ c c' i j h]

/-- INTERNAL: row-relabelling congruence for `chooseScale`. -/
theorem chooseScale_row [DecidableEq T] [DecidableEq N] (θ : ℕ) (tb : Tables T N)
    (c c' : Coins (ℕ × ℕ))
    (i j : ℕ) (h : ∀ k : ℕ, ((i, k) ∈ c.heads' ↔ (j, k) ∈ c'.heads')) :
    chooseScale θ tb c i = chooseScale θ tb c' j := by
  funext smp A α ℓ st
  unfold chooseScale
  rw [zeroRun_row θ c c' i j h]

/-- INTERNAL: row-relabelling congruence for `sampleInternal`. -/
theorem sampleInternal_row [DecidableEq T] [DecidableEq N] (θ : ℕ) (tb : Tables T N)
    (c c' : Coins (ℕ × ℕ))
    (i j : ℕ) (h : ∀ k : ℕ, ((i, k) ∈ c.heads' ↔ (j, k) ∈ c'.heads')) :
    sampleInternal θ tb c i = sampleInternal θ tb c' j := by
  funext smp A α ℓ jj st
  unfold sampleInternal
  rw [zeroRun_row θ c c' i j h]

/-- INTERNAL: row-relabelling congruence for `repetition`. -/
theorem repetition_row [DecidableEq T] [DecidableEq N] (θ : ℕ) (tb : Tables T N)
    (c c' : Coins (ℕ × ℕ))
    (i j : ℕ) (h : ∀ k : ℕ, ((i, k) ∈ c.heads' ↔ (j, k) ∈ c'.heads')) :
    repetition θ tb c i = repetition θ tb c' j := by
  funext S st
  unfold repetition
  rw [terminalSample_row θ tb c c' i j h, chooseScale_row θ tb c c' i j h,
    sampleInternal_row θ tb c c' i j h]

/-- INTERNAL: core `i` on `c` is the same charged program (value, cost, space) as core `j` on `c'` whenever row `i` of `c` equals row `j` of `c'`; the coins and the core index reach the core only through `drawBit`. -/
theorem core_row [DecidableEq T] [DecidableEq N] (tb : Tables T N)
    (c c' : Coins (ℕ × ℕ))
    (i j : ℕ) (h : ∀ k : ℕ, ((i, k) ∈ c.heads' ↔ (j, k) ∈ c'.heads')) :
    core tb c i = core tb c' j := by
  funext nr S
  unfold core
  have hr : ∀ θ, repetition θ tb c i = repetition θ tb c' j :=
    fun θ => repetition_row θ tb c c' i j h
  simp only [hr]

end

end CoreRows

/-- Program core i reads only the bits (i, ·). Its value therefore equals the value of core 0 on any bit family whose row 0 copies row i of c. This locality fact lets the joint law of the cores factor. -/
theorem coreNum_local {T N : Type} [DecidableEq T] [DecidableEq N] (tb : CFG.Program.Tables T N) (c c' : Arlib.Computation.Coins (ℕ × ℕ)) (i nr : ℕ) (S : N) (h : ∀ k : ℕ, ((i, k) ∈ c.heads' ↔ (0, k) ∈ c'.heads')) : (CFG.Program.core tb c i nr S).val = CFG.Interface.coreNum tb c' 0 nr S := by
  rw [CoreRows.core_row tb c c' i 0 h]
  rfl

/-- INTERNAL: the value of the Line-5 core loop, folded from an arbitrary accumulator, is the
accumulator followed by the core numerators. The induction behind `repeatFor_cores_val`. -/
theorem foldl_cores_val {T N : Type} [DecidableEq T] [DecidableEq N]
    (tb : CFG.Program.Tables T N) (c : Arlib.Computation.Coins (ℕ × ℕ)) (n nr : ℕ) (S : N)
    (l : List ℕ) : ∀ acc : List ℕ,
    (Arlib.Computation.Charged.foldl (fun (acc : List ℕ) (i : ℕ) =>
      CFG.Program.core tb c i nr S >>= fun num =>
        CFG.Model.Operations.chargeN CFG.Model.Operations.Op.copyWord (4 * n) >>=
          fun _ => pure (acc ++ [num])) l acc).val =
      acc ++ l.map fun i => CFG.Interface.coreNum tb c i nr S := by
  induction l with
  | nil => intro acc; simp
  | cons x l ih =>
    intro acc
    rw [Arlib.Computation.Charged.val_foldl_cons, ih]
    simp

/-- The value of the program's Line-5 loop, which runs n_s bounded cores and copies their numerators, is the list of core-i numerators for i < n_s, in order. The proof is by induction on n_s. -/
theorem repeatFor_cores_val {T N : Type} [DecidableEq T] [DecidableEq N] (tb : CFG.Program.Tables T N) (c : Arlib.Computation.Coins (ℕ × ℕ)) (n nr ns : ℕ) (S : N) : (Arlib.Computation.Charged.repeatFor (fun (i : ℕ) (acc : List ℕ) => CFG.Program.core tb c i nr S >>= fun num => CFG.Model.Operations.chargeN CFG.Model.Operations.Op.copyWord (4 * n) >>= fun _ => pure (acc ++ [num])) ns []).val = (List.range ns).map fun i => CFG.Interface.coreNum tb c i nr S := by
  unfold Arlib.Computation.Charged.repeatFor
  rw [foldl_cores_val, List.nil_append]

/-- On a fixed bit family, the estimate one program run returns is 0 when the table bit E(S,n) is false. Otherwise it is the pseudocode median of the n_s core numerators, each divided by n_r. -/
theorem estOn_eq {T N : Type} [Fintype T] [Fintype N] [DecidableEq T] [DecidableEq N] (G : CFG.CNFGrammar T N) (n nr ns : ℕ) (c : Arlib.Computation.Coins (ℕ × ℕ)) : CFG.Interface.estOn G n nr ns c = if (CFG.Interface.tables G n nr).prod G.start n = true then CFG.Pseudocode.median (((List.range ns).map fun i => CFG.Interface.coreNum (CFG.Interface.tables G n nr) c i nr G.start).map fun x => (x : ℚ) / (nr : ℚ)) else 0 := by
  by_cases h : (Interface.tables G n nr).prod G.start n = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
    unfold Interface.estOn Program.countCFG
    simp only [Arlib.Computation.Charged.val_bind, Interface.val_setup, Interface.val_tableRead, h,
      Bool.not_true, Bool.false_eq_true, ite_false, Arlib.Computation.Charged.val_pure]
    rw [repeatFor_cores_val]
    have hmed := selectRank_div_eq_median (4 * n) nr
      ((List.range ns).map fun i => Interface.coreNum (Interface.tables G n nr) c i nr G.start)
    rw [List.length_map, List.length_range] at hmed
    -- the statement casts the `List ℕ` through the list monad; this is `List.map Nat.cast`,
    -- so the rewrite closes the goal up to `rfl`
    rw [hmed]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]
    unfold Interface.estOn Program.countCFG
    simp only [Arlib.Computation.Charged.val_bind, Interface.val_setup, Interface.val_tableRead, h,
      Bool.not_false, ite_true, Arlib.Computation.Charged.val_pure]

namespace TapeRows

open Arlib.Computation

/-- INTERNAL: the one-position step of the fold defining `Run.heads` (one fair bit, insert on heads). -/
noncomputable abbrev step : Finset (ℕ × ℕ) → ℕ × ℕ → PMF (Finset (ℕ × ℕ)) :=
  fun s idx => do
    let b ← Run.fairBit
    pure (if b then insert idx s else s)

/-- INTERNAL: folding the tape step from `s` is folding from `∅` and taking the union with `s`. -/
theorem foldlM_union (l : List (ℕ × ℕ)) : ∀ s : Finset (ℕ × ℕ),
    l.foldlM step s = (s ∪ ·) <$> l.foldlM step ∅ := by
  induction l with
  | nil => intro s; simp
  | cons x l ih =>
    intro s
    simp only [List.foldlM_cons, bind_assoc, pure_bind, map_bind]
    congr 1
    funext b
    rw [ih, ih (if b then insert x ∅ else ∅), ← comp_map]
    congr 1
    funext t
    cases b <;> simp [Finset.insert_union]

/-- INTERNAL: folding over relabelled positions is the relabelled fold. -/
theorem foldlM_image (g : ℕ × ℕ → ℕ × ℕ) (l : List (ℕ × ℕ)) : ∀ s : Finset (ℕ × ℕ),
    (l.map g).foldlM step (s.image g) = Finset.image g <$> l.foldlM step s := by
  induction l with
  | nil => intro s; simp
  | cons x l ih =>
    intro s
    simp only [List.map_cons, List.foldlM_cons, bind_assoc, pure_bind, map_bind]
    congr 1
    funext b
    rw [← ih]
    cases b <;> simp [Finset.image_insert]

/-- INTERNAL: every head produced by the fold is an initial head or a visited position. -/
theorem foldlM_support (l : List (ℕ × ℕ)) : ∀ s₀ s : Finset (ℕ × ℕ),
    s ∈ (l.foldlM step s₀).support → ∀ p ∈ s, p ∈ s₀ ∨ p ∈ l := by
  induction l with
  | nil =>
    intro s₀ s hs p hp
    change s ∈ (PMF.pure s₀).support at hs
    rw [PMF.support_pure, Set.mem_singleton_iff] at hs
    subst hs; exact Or.inl hp
  | cons x l ih =>
    intro s₀ s hs p hp
    simp only [List.foldlM_cons, bind_assoc, pure_bind] at hs
    erw [PMF.mem_support_bind_iff] at hs
    obtain ⟨b, -, hb⟩ := hs
    rcases ih _ s hb p hp with h | h
    · cases b
      · exact Or.inl (by simpa using h)
      · rcases Finset.mem_insert.1 (by simpa using h) with h | h
        · exact Or.inr (by simp [h])
        · exact Or.inl h
    · exact Or.inr (List.mem_cons_of_mem _ h)


/-- INTERNAL: move a position to row `m`, keeping its column. -/
def toRow (m : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (m, p.2)

/-- INTERNAL: the window of `m+1` rows is the window of `m` rows followed by row `m`. -/
theorem window_succ (m B : ℕ) :
    Run.window (m + 1) B = Run.window m B ++ (Run.window 1 B).map (toRow m) := by
  simp [Run.window, List.range_succ, List.flatMap_append, toRow, Function.comp_def]

/-- INTERNAL: the tape of `m+1` rows is an independent draw of `m` rows and a one-row tape shifted to row `m`. -/
theorem heads_succ (m B : ℕ) :
    Run.heads (m + 1) B =
      Run.heads m B >>= fun s => (fun t => s ∪ t.image (toRow m)) <$> Run.heads 1 B := by
  show (Run.window (m + 1) B).foldlM step ∅ = _
  rw [window_succ, List.foldlM_append]
  congr 1
  funext s
  have h := foldlM_image (toRow m) (Run.window 1 B) ∅
  rw [Finset.image_empty] at h
  rw [foldlM_union, h, ← comp_map]
  rfl

/-- INTERNAL: every head of the `m`-row tape lies in a row `< m`. -/
theorem heads_support (m B : ℕ) (s : Finset (ℕ × ℕ)) (hs : s ∈ (Run.heads m B).support)
    (p : ℕ × ℕ) (hp : p ∈ s) : p.1 < m := by
  rcases foldlM_support _ ∅ s hs p hp with h | h
  · simp at h
  · simp only [Run.window, List.mem_flatMap, List.mem_range, List.mem_map] at h
    obtain ⟨i, hi, k, -, rfl⟩ := h
    exact hi

/-- INTERNAL: core numerators on rows with equal bits are equal; two applications of `coreNum_local`. -/
theorem coreNum_row_congr {T N : Type} [DecidableEq T] [DecidableEq N]
    (tb : Program.Tables T N) (c c' : Coins (ℕ × ℕ)) (i j nr : ℕ) (S : N)
    (h : ∀ k, (i, k) ∈ c.heads' ↔ (j, k) ∈ c'.heads') :
    Interface.coreNum tb c i nr S = Interface.coreNum tb c' j nr S := by
  set X : Coins (ℕ × ℕ) :=
    Coins.ofFinset ((c.heads'.filter fun p => p.1 = i).image fun p => (0, p.2)) with hXdef
  have hX : ∀ k, (i, k) ∈ c.heads' ↔ (0, k) ∈ X.heads' := by
    intro k
    simp only [hXdef, Coins.heads'_ofFinset, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq,
      true_and]
    constructor
    · intro hk; exact ⟨(i, k), ⟨hk, rfl⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, ⟨hab, rfl⟩, rfl⟩; exact hab
  have h1 := coreNum_local tb c X i nr S hX
  have h2 := coreNum_local tb c' X j nr S (fun k => (h k).symm.trans (hX k))
  exact h1.trans h2.symm

/-- INTERNAL: `PMF.bind` depends only on the continuation over the support. -/
theorem bind_congr_support {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha
    simp [ha]

/-- INTERNAL: `PMF` map depends only on the function over the support. -/
theorem map_congr_support {α β : Type} (p : PMF α) (f g : α → β)
    (h : ∀ a ∈ p.support, f a = g a) : f <$> p = g <$> p := by
  show p.bind (PMF.pure ∘ f) = p.bind (PMF.pure ∘ g)
  exact bind_congr_support p _ _ fun a ha => by simp [h a ha]

/-- INTERNAL: the proof of `CFG.cores_joint_law`, by induction on the number of cores, adding row `m` at the end. -/
theorem cores_joint_law_proof {T N : Type} [Fintype T] [Fintype N] [DecidableEq T] [DecidableEq N]
    (G : CFG.CNFGrammar T N) (n nr ns : ℕ) :
    (CFG.Run.tape ns (CFG.Program.coreLimit G.size n nr)).map
      (fun c => (List.range ns).map fun i =>
        CFG.Interface.coreNum (CFG.Interface.tables G n nr) c i nr G.start) =
      (List.range ns).mapM fun _ => CFG.Pseudocode.boundedCore G n nr := by
  set B := Program.coreLimit G.size n nr
  set tb := Interface.tables G n nr
  set S := G.start
  induction ns with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.mapM_nil]
    exact PMF.map_const _ _
  | succ m ih =>
    have key : ∀ s ∈ (Run.heads m B).support, ∀ t ∈ (Run.heads 1 B).support,
        (List.range m ++ [m]).map (fun i =>
          Interface.coreNum tb (Coins.ofFinset (s ∪ t.image (toRow m))) i nr S) =
        (List.range m).map (fun i => Interface.coreNum tb (Coins.ofFinset s) i nr S) ++
          [Interface.coreNum tb (Coins.ofFinset t) 0 nr S] := by
      intro s hs t ht
      rw [List.map_append]
      refine congrArg₂ (· ++ ·) ?_ ?_
      · refine List.map_congr_left fun i hi => ?_
        rw [List.mem_range] at hi
        refine coreNum_row_congr tb _ _ i i nr S fun k => ?_
        simp only [Coins.heads'_ofFinset, Finset.mem_union, Finset.mem_image, toRow,
          Prod.mk.injEq]
        constructor
        · rintro (h | ⟨p, -, h1, -⟩)
          · exact h
          · omega
        · exact fun h => Or.inl h
      · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
        refine coreNum_local tb _ _ m nr S fun k => ?_
        simp only [Coins.heads'_ofFinset, Finset.mem_union, Finset.mem_image, toRow,
          Prod.mk.injEq, true_and]
        constructor
        · rintro (h | ⟨p, hp, h2⟩)
          · exact absurd (heads_support m B s hs _ h) (lt_irrefl m)
          · have h0 := heads_support 1 B t ht p hp
            have : p = (0, k) := Prod.ext (by omega) h2
            exact this ▸ hp
        · exact fun h => Or.inr ⟨(0, k), h, rfl⟩
    rw [List.range_succ, List.mapM_append, ← ih]
    unfold Pseudocode.boundedCore Run.tape
    rw [heads_succ m B]
    simp only [List.mapM_cons, List.mapM_nil, ← PMF.monad_map_eq_map, map_bind, ← comp_map,
      bind_map_left, bind_pure_comp, Function.comp_def, map_pure]
    refine bind_congr_support (Run.heads m B) _ _ fun s hs => ?_
    exact map_congr_support _ _ _ fun t ht => key s hs t ht

end TapeRows

/-- Under the fair-bit tape of n_s rows, the list of the n_s program core numerators has the law of n_s independent draws of the pseudocode's `boundedCore`. This is the independence of the cores, derived from the product structure of the tape, not assumed. -/
theorem cores_joint_law {T N : Type} [Fintype T] [Fintype N] [DecidableEq T] [DecidableEq N] (G : CFG.CNFGrammar T N) (n nr ns : ℕ) : (CFG.Run.tape ns (CFG.Program.coreLimit G.size n nr)).map (fun c => (List.range ns).map fun i => CFG.Interface.coreNum (CFG.Interface.tables G n nr) c i nr G.start) = (List.range ns).mapM fun _ => CFG.Pseudocode.boundedCore G n nr := by
  exact TapeRows.cores_joint_law_proof G n nr ns

/-- Top rung, with no hypotheses: the law of the estimate in one charged program run equals the pseudocode law `countCFGLaw`. Every probability claim about `est` is transported through this equality. -/
theorem cfgLaw_val_eq_countCFGLaw {T N : Type} [Fintype T] [Fintype N] [DecidableEq T] [DecidableEq N] (G : CFG.CNFGrammar T N) (n : ℕ) (ε δ : ℝ) : (CFG.Run.cfgLaw G n ε δ).map Arlib.Computation.Charged.val = CFG.Pseudocode.countCFGLaw G n ε δ := by
  unfold CFG.Run.cfgLaw CFG.Pseudocode.countCFGLaw CFG.Pseudocode.countCFG
  rw [PMF.map_comp]
  set nr := Run.repetitions ε
  set ns := Run.cores δ
  -- The value of one program run on a fixed bit family is `estOn` (by `rfl`).
  have hfun : (Arlib.Computation.Charged.val ∘ Program.countCFG G n nr ns) =
      fun c => Interface.estOn G n nr ns c := by
    funext c; rfl
  rw [hfun]
  have hp : (Interface.tables G n nr).prod G.start n =
      decide (Pseudocode.productive G G.start n) :=
    tables_prod_eq G n nr G.start n le_rfl
  simp only [estOn_eq, hp]
  by_cases h : Pseudocode.productive G G.start n
  · simp only [h, decide_true, ite_true]
    have hc : (fun c : Arlib.Computation.Coins (ℕ × ℕ) => Pseudocode.median
        (((List.range ns).map fun i =>
            Interface.coreNum (Interface.tables G n nr) c i nr G.start).map
          fun x => (x : ℚ) / (nr : ℚ))) =
        (fun nums : List ℕ => Pseudocode.median (nums.map fun x => (x : ℚ) / (nr : ℚ))) ∘
          (fun c => (List.range ns).map fun i =>
            Interface.coreNum (Interface.tables G n nr) c i nr G.start) := rfl
    rw [hc, ← PMF.map_comp, cores_joint_law, ← PMF.bind_pure_comp]
    rfl
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    exact PMF.map_const _ _

end CFG

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* proved · `tables_prod_eq` via `ProdDP` (CNF derivation splitting, productivity recurrence, DP fold invariants)
* proved · `coreNum_local` via `CoreRows.core_row` (coins reach the core only through `drawBit`)
* proved · `selectRank_div_eq_median` via `mergeSort_map_div` (sorted permutations are equal)
* proved · `repeatFor_cores_val` by induction (`foldl_cores_val`)
* proved · `estOn_eq` from `repeatFor_cores_val`, `selectRank_div_eq_median` (both still `sorry`)
* proved · `cores_joint_law` via `TapeRows.cores_joint_law_proof` (tape row split + `coreNum_local`, still `sorry`)
* proved · `cfgLaw_val_eq_countCFGLaw` assembled from `estOn_eq`, `tables_prod_eq`, `cores_joint_law` (those still `sorry`)
-/
