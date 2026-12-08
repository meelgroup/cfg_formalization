import CFG.Model.Prior
import CFG.Model.Run
import CFG.Meta.ModelClosure
import CFG.Interface.Encoding
import CFG.Interface.Pseudocode
import CFG.Interface.ProgramModel

/-!
# The coin window of `countCFG`

`countCFG G n nr ns c` depends on the coin family `c` only through the bits
`(i, k)` with `i < ns` and `k < θ = coreLimit G.size n nr`: core `i` reads only
row `i`, and every bit it reads has index below its spent budget, which never
exceeds `θ`.  This is the locality fact behind "the `n_s` core outputs are
independent" in the proof of `thm:main-new`.

The proof is a small relational Hoare logic: `Good p p' Q` says that two charged
programs are *equal* (value, cost and space) and that the common value satisfies
`Q`.  The invariant carried through every block of a bounded core is
`Inv st : st.bit ≤ st.spent`: a bit is drawn only after a passing budget check,
which raises `spent` past the current bit index while keeping `spent ≤ θ`.
-/

namespace CFG.Analysis.TapeWindow

open Arlib.Computation (Charged Coins)
open CFG.Program

/-- INTERNAL: relational Hoare triple for charged programs: `p` and `p'` are equal (value, cost and space) and their common value satisfies `Q`. -/
def Good {α : Type} (p p' : Prog α) (Q : α → Prop) : Prop := p = p' ∧ Q p.val

/-- INTERNAL: `Good` rule for `pure`. -/
theorem good_pure {α : Type} {Q : α → Prop} (a : α) (h : Q a) : Good (pure a) (pure a) Q :=
  ⟨rfl, h⟩

/-- INTERNAL: a bind depends on its continuation only at the value actually produced. -/
theorem bind_congr_at {α β : Type} (p : Prog α) (f g : α → Prog β) (h : f p.val = g p.val) :
    p >>= f = p >>= g := by
  apply Charged.ext <;> simp [h]

/-- INTERNAL: `Good` rule for `>>=`; the continuations need only agree on values satisfying the precondition. -/
theorem good_bind {α β : Type} {p p' : Prog α} {f g : α → Prog β} {Q1 : α → Prop} {Q2 : β → Prop}
    (hp : Good p p' Q1) (hf : ∀ a, Q1 a → Good (f a) (g a) Q2) :
    Good (p >>= f) (p' >>= g) Q2 := by
  obtain ⟨rfl, hq⟩ := hp
  obtain ⟨he, hq2⟩ := hf _ hq
  exact ⟨bind_congr_at _ _ _ he, by simpa using hq2⟩

/-- INTERNAL: one unrolling of `Charged.foldl` as a bind. -/
theorem foldl_cons_bind {α β : Type} (f : β → α → Prog β) (a : α) (l : List α) (b : β) :
    Charged.foldl f (a :: l) b = f b a >>= fun b' => Charged.foldl f l b' := rfl

/-- INTERNAL: `Good` rule for `Charged.foldl` with a loop invariant `Q`. -/
theorem good_foldl {α β : Type} (Q : β → Prop) (f g : β → α → Prog β) :
    ∀ (l : List α) (b : β), Q b → (∀ b a, a ∈ l → Q b → Good (f b a) (g b a) Q) →
    Good (Charged.foldl f l b) (Charged.foldl g l b) Q := by
  intro l
  induction l with
  | nil => intro b hb _; exact ⟨rfl, hb⟩
  | cons a l ih =>
    intro b hb h
    obtain ⟨he, hq⟩ := h b a (by simp) hb
    obtain ⟨he2, hq2⟩ := ih _ hq (fun b a' ha' hb' => h b a' (by simp [ha']) hb')
    refine ⟨?_, ?_⟩
    · rw [foldl_cons_bind, foldl_cons_bind, ← he]
      exact bind_congr_at _ _ _ he2
    · simpa using hq2


/-- INTERNAL: `Good` rule for `Charged.foldlWhile` with a loop invariant `Q`. -/
theorem good_foldlWhile {α β : Type} (Q : β → Prop) (f g : β → α → Prog (Option β)) :
    ∀ (l : List α) (b : β), Q b →
    (∀ b a, a ∈ l → Q b → f b a = g b a ∧ ∀ b', (f b a).val = some b' → Q b') →
    Good (Charged.foldlWhile f l b) (Charged.foldlWhile g l b) Q := by
  intro l
  induction l with
  | nil => intro b hb _; exact ⟨rfl, hb⟩
  | cons a l ih =>
    intro b hb h
    obtain ⟨he, hq⟩ := h b a (by simp) hb
    have ih' := fun b' (hb' : Q b') => ih b' hb' (fun b a' ha' hb' => h b a' (by simp [ha']) hb')
    rw [Charged.foldlWhile, Charged.foldlWhile]
    rw [← he]
    split
    · exact ⟨rfl, hb⟩
    · rename_i b' heq
      obtain ⟨e2, q2⟩ := ih' b' (hq b' heq)
      rw [e2]
      rw [e2] at q2
      exact ⟨rfl, q2⟩


open CFG.Model.Operations

/-- INTERNAL: `Good` rule for a shared `if`. -/
theorem good_ite {α : Type} {c : Prop} [Decidable c] {a a' b b' : Prog α} {Q : α → Prop}
    (h1 : c → Good a a' Q) (h2 : ¬ c → Good b b' Q) :
    Good (if c then a else b) (if c then a' else b') Q := by
  by_cases hc : c
  · simpa [hc] using h1 hc
  · simpa [hc] using h2 hc

/-- INTERNAL: a program is `Good` against itself with the trivial postcondition. -/
theorem good_same {α : Type} (p : Prog α) : Good p p (fun _ => True) := ⟨rfl, trivial⟩

/-- INTERNAL: `Good` rule for `loopUntil` with a loop invariant `Q`. -/
theorem good_loopUntil {α β : Type} (Q : β → Prop) (stop : β → Bool) (f g : β → α → Prog β)
    (l : List α) (b : β) (hb : Q b)
    (h : ∀ b a, a ∈ l → Q b → stop b = false → Good (f b a) (g b a) Q) :
    Good (loopUntil stop f l b) (loopUntil stop g l b) Q := by
  unfold loopUntil
  apply good_foldlWhile Q _ _ l b hb
  intro b a ha hb
  by_cases hs : stop b = true
  · simp [hs]
  · have hs' : stop b = false := by simpa using hs
    obtain ⟨he, hq⟩ := h b a ha hb hs'
    refine ⟨by simp [hs', he], ?_⟩
    intro b' hb'
    simp [hs'] at hb'
    subst hb'
    exact hq

/-- INTERNAL: the invariant carried through a bounded core: it never has read more bits than
it has spent operations. -/
def Inv (st : St) : Prop := st.bit ≤ st.spent

/-- INTERNAL: the budget check preserves `Inv`, and when it lets a block through, the bit index is strictly below `spent ≤ θ`.
-/
theorem good_guard (θ c : ℕ) (st : St) (hst : Inv st) :
    Good (Program.guard θ c st) (Program.guard θ c st)
      (fun st' => Inv st' ∧ (st'.aborted = false → st'.bit < st'.spent ∧ st'.spent ≤ θ)) := by
  refine ⟨rfl, ?_⟩
  unfold Program.guard
  by_cases ha : st.aborted = true
  · simp [ha]; exact hst
  · simp only [ha]
    simp [budgetCheck]
    unfold Inv at hst
    split_ifs with hc
    · simp only [Charged.val_pure, Inv, opCost, reserve] at hc ⊢
      refine ⟨by omega, fun _ => ⟨by omega, by omega⟩⟩
    · simp [Inv, hst]

/-- INTERNAL: a pure charging fold over `Unit`. -/
theorem good_unitFold {α : Type} (f : Unit → α → Prog Unit) (l : List α) :
    Good (Charged.foldl f l ()) (Charged.foldl f l ()) (fun _ => True) := ⟨rfl, trivial⟩

/-- INTERNAL: a block preserves `Inv`. -/
theorem good_block (θ : ℕ) (ops : List (Op × ℕ)) (st : St) (hst : Inv st) :
    Good (block θ ops st) (block θ ops st) Inv := by
  unfold block
  apply good_bind (good_guard θ _ st hst)
  rintro st' ⟨h1, -⟩
  apply good_ite
  · intro; exact good_pure _ h1
  · intro
    exact good_bind (good_unitFold _ _) (fun _ _ => good_pure _ h1)

/-- INTERNAL: two coin families agree on row `i` below `θ`. -/
def Agree (c c' : Coins (ℕ × ℕ)) (i θ : ℕ) : Prop :=
  ∀ k, k < θ → ((i, k) ∈ c.heads' ↔ (i, k) ∈ c'.heads')

/-- INTERNAL: a single draw (value and charge) depends only on the membership of its index. -/
theorem drawBit_congr (c c' : Coins (ℕ × ℕ)) (idx : ℕ × ℕ)
    (h : idx ∈ c.heads' ↔ idx ∈ c'.heads') : drawBit c idx = drawBit c' idx := by
  unfold drawBit
  have e : (Coins.flip idx c : Prog Bool) = Coins.flip idx c' := by
    show Charged.op _ (decide (idx ∈ c.heads')) = Charged.op _ (decide (idx ∈ c'.heads'))
    simp only [h]
  rw [e]

/-- INTERNAL: a random-bit trial reads index `< θ`, so it is equal on window-agreeing coins, and it preserves `Inv`.
-/
theorem good_bitTrial (θ : ℕ) (c c' : Coins (ℕ × ℕ)) (i : ℕ) (hW : Agree c c' i θ)
    (st : St) (hst : Inv st) :
    Good (bitTrial θ c i st) (bitTrial θ c' i st) (fun x => Inv x.1) := by
  unfold bitTrial
  apply good_bind (good_guard θ _ st hst)
  rintro st' ⟨h1, h2⟩
  apply good_ite
  · intro; exact good_pure _ h1
  · intro hab
    have hb := h2 (by simpa using hab)
    refine good_bind (Q1 := fun _ => True)
      ⟨drawBit_congr _ _ _ (hW _ (by omega)), trivial⟩ (fun b _ => good_pure _ ?_)
    show st'.bit + 1 ≤ st'.spent
    omega

/-- INTERNAL: `zeroRun` is equal on window-agreeing coins and preserves `Inv`. -/
theorem good_zeroRun (θ : ℕ) (c c' : Coins (ℕ × ℕ)) (i : ℕ) (hW : Agree c c' i θ)
    (m : ℕ) (st : St) (hst : Inv st) :
    Good (zeroRun θ c i m st) (zeroRun θ c' i m st) (fun x => Inv x.1) := by
  unfold zeroRun
  refine good_bind (Q1 := fun x => Inv x.1) ?_ (fun x hx => good_pure _ hx)
  apply good_loopUntil (fun x : St × ℕ × Bool => Inv x.1) _ _ _ _ _ hst
  rintro ⟨s, z, b⟩ a - hs -
  apply good_bind (good_bitTrial θ c c' i hW s hs)
  rintro ⟨s', b'⟩ hs'
  exact good_pure _ hs'

section CoinFree

variable {T N : Type}

/-- INTERNAL: a fold of blocks preserves `Inv`. -/
theorem good_blocks {α : Type} (θ : ℕ) (ops : List (Op × ℕ)) (l : List α) (st : St)
    (hst : Inv st) :
    Good (Charged.foldl (fun (st : St) (_ : α) => block θ ops st) l st)
      (Charged.foldl (fun (st : St) (_ : α) => block θ ops st) l st) Inv :=
  good_foldl Inv _ _ l st hst (fun b _ _ hb => good_block θ ops b hb)

/-- INTERNAL: `fillCell` (coin-free) preserves `Inv`. -/
theorem good_fillCell [DecidableEq N] (θ : ℕ) (tb : Tables T N) (r1 r2 : Rec T N) (k : ℕ)
    (x : St × Chart N) (i j : ℕ) (hx : Inv x.1) :
    Good (fillCell θ tb r1 r2 k x i j) (fillCell θ tb r1 r2 k x i j) (fun y => Inv y.1) := by
  unfold fillCell
  apply good_bind (good_block _ _ _ hx)
  intro st hst
  apply good_bind (good_blocks _ _ _ _ hst)
  intro st hst
  apply good_foldl (fun y : St × Chart N => Inv y.1) _ _ _ _ hst
  rintro ⟨s, ch⟩ ρ - hs
  apply good_bind (good_block _ _ _ hs)
  intro st hst
  apply good_ite
  · intro; exact good_pure _ hst
  · intro
    apply good_bind (Q1 := fun z : St × Bool => Inv z.1)
    · apply good_loopUntil (fun z : St × Bool => Inv z.1) _ _ _ _ _ hst
      rintro ⟨s, bb⟩ a - hs -
      apply good_bind (good_block _ _ _ hs)
      intro st hst; exact good_pure _ hst
    · intro z hz; exact good_pure _ hz

/-- INTERNAL: `fillCols` (coin-free) preserves `Inv`. -/
theorem good_fillCols [DecidableEq N] (θ : ℕ) (tb : Tables T N) (r1 r2 : Rec T N)
    (k upto : ℕ) (x : St × Chart N × ℕ) (hx : Inv x.1) :
    Good (fillCols θ tb r1 r2 k upto x) (fillCols θ tb r1 r2 k upto x) (fun y => Inv y.1) := by
  unfold fillCols
  apply good_bind (Q1 := fun y : St × Chart N => Inv y.1)
  · apply good_loopUntil (fun y : St × Chart N => Inv y.1) _ _ _ _ _ hx
    rintro y j - hy -
    apply good_loopUntil (fun y : St × Chart N => Inv y.1) _ _ _ _ _ hy
    rintro y i - hy -
    exact good_fillCell _ _ _ _ _ _ _ _ hy
  · intro y hy; exact good_pure _ hy

/-- INTERNAL: `fillRows` (coin-free) preserves `Inv`. -/
theorem good_fillRows [DecidableEq N] (θ : ℕ) (tb : Tables T N) (r1 r2 : Rec T N)
    (k ℓ downto : ℕ) (x : St × Chart N × ℕ) (hx : Inv x.1) :
    Good (fillRows θ tb r1 r2 k ℓ downto x) (fillRows θ tb r1 r2 k ℓ downto x)
      (fun y => Inv y.1) := by
  unfold fillRows
  apply good_bind (Q1 := fun y : St × Chart N => Inv y.1)
  · apply good_loopUntil (fun y : St × Chart N => Inv y.1) _ _ _ _ _ hx
    rintro y j - hy -
    apply good_loopUntil (fun y : St × Chart N => Inv y.1) _ _ _ _ _ hy
    rintro y i - hy -
    exact good_fillCell _ _ _ _ _ _ _ _ hy
  · intro y hy; exact good_pure _ hy

/-- INTERNAL: `testRules` (coin-free) preserves `Inv`. -/
theorem good_testRules (θ : ℕ) (r1 r2 : Rec T N) (k ℓ : ℕ) (temp : Chart N) (k' : ℕ)
    (rules : List (BinRule N)) (st : St) (hst : Inv st) :
    Good (testRules θ r1 r2 k ℓ temp k' rules st) (testRules θ r1 r2 k ℓ temp k' rules st)
      (fun y => Inv y.1) := by
  unfold testRules
  apply good_loopUntil (fun z : St × Bool => Inv z.1) _ _ _ _ _ hst
  rintro ⟨s, bb⟩ a - hs -
  apply good_bind (good_block _ _ _ hs)
  intro st hst; exact good_pure _ hst

end CoinFree

section CoinFree2

variable {T N : Type}

/-- INTERNAL: `memTest` (coin-free) preserves `Inv`. -/
theorem good_memTest [DecidableEq N] (θ : ℕ) (tb : Tables T N) (A : N) (ℓ : ℕ)
    (ρ : BinRule N) (k : ℕ) (r1 r2 : Rec T N) (st : St) (hst : Inv st) :
    Good (memTest θ tb A ℓ ρ k r1 r2 st) (memTest θ tb A ℓ ρ k r1 r2 st)
      (fun y => Inv y.1) := by
  unfold memTest
  dsimp only
  apply good_bind (good_block _ _ _ hst)
  intro st hst
  apply good_bind (good_blocks _ _ _ _ hst)
  intro st hst
  apply good_bind (good_testRules _ _ _ _ _ _ _ _ _ hst)
  intro a ha
  apply good_ite
  · intro; exact good_pure _ ha
  intro
  apply good_bind (Q1 := fun x : TestSt N => Inv x.st)
  · apply good_loopUntil (fun x : TestSt N => Inv x.st) _ _ _ _ _ ha
    rintro x k' - hx -
    apply good_ite
    · intro
      apply good_bind (good_fillCols _ _ _ _ _ _ _ hx)
      intro y hy
      apply good_bind (good_block _ _ _ hy)
      intro st hst
      apply good_bind (good_testRules _ _ _ _ _ _ _ _ _ hst)
      intro z hz
      exact good_pure _ hz
    · intro
      apply good_bind (good_fillRows _ _ _ _ _ _ _ _ hx)
      intro y hy
      apply good_bind (good_block _ _ _ hy)
      intro st hst
      apply good_bind (good_testRules _ _ _ _ _ _ _ _ _ hst)
      intro z hz
      exact good_pure _ hz
  intro x1 hx1
  apply good_ite
  · intro; exact good_pure _ hx1
  intro
  apply good_ite
  · intro
    apply good_bind (good_fillCols _ _ _ _ _ _ _ hx1)
    intro y hy
    apply good_bind (Q1 := fun x : TestSt N => Inv x.st)
    · apply good_loopUntil (fun x : TestSt N => Inv x.st) _ _ _ _ _ hy
      rintro x k' - hx -
      apply good_bind (good_block _ _ _ hx)
      intro st hst
      apply good_bind (good_testRules _ _ _ _ _ _ _ _ _ hst)
      intro z hz
      exact good_pure _ hz
    · intro x2 hx2; exact good_pure _ hx2
  · intro
    apply good_bind (good_fillRows _ _ _ _ _ _ _ _ hx1)
    intro y hy
    apply good_bind (Q1 := fun x : TestSt N => Inv x.st)
    · apply good_loopUntil (fun x : TestSt N => Inv x.st) _ _ _ _ _ hy
      rintro x k' - hx -
      apply good_bind (good_block _ _ _ hx)
      intro st hst
      apply good_bind (good_testRules _ _ _ _ _ _ _ _ _ hst)
      intro z hz
      exact good_pure _ hz
    · intro x2 hx2; exact good_pure _ hx2

/-- INTERNAL: `storeChart` (coin-free) preserves `Inv`. -/
theorem good_storeChart (θ : ℕ) (tb : Tables T N) (ℓ : ℕ) (st : St) (hst : Inv st) :
    Good (storeChart θ tb ℓ st) (storeChart θ tb ℓ st) Inv := by
  unfold storeChart
  dsimp only
  apply good_bind (Q1 := Inv)
  · apply good_loopUntil Inv _ _ _ _ _ hst
    rintro s a - hs -
    apply good_bind (good_block _ _ _ hs)
    intro st hst
    exact good_blocks _ _ _ _ hst
  · intro st hst
    exact good_blocks _ _ _ _ hst

/-- INTERNAL: `terminalChart` (coin-free) preserves `Inv`. -/
theorem good_terminalChart [DecidableEq T] (θ : ℕ) (tb : Tables T N) (a : T) (st : St)
    (hst : Inv st) :
    Good (terminalChart θ tb a st) (terminalChart θ tb a st) (fun y => Inv y.1) := by
  unfold terminalChart
  apply good_bind (good_blocks _ _ _ _ hst)
  intro st hst
  apply good_bind (good_blocks _ _ _ _ hst)
  intro st hst
  exact good_pure _ hst

end CoinFree2

section Coins

variable {T N : Type}

/-- INTERNAL: `terminalSample` is equal on window-agreeing coins and preserves `Inv`. -/
theorem good_terminalSample [DecidableEq T] (θ : ℕ) (tb : Tables T N) (c c' : Coins (ℕ × ℕ))
    (i : ℕ) (hW : Agree c c' i θ) (A : N) (st : St) (hst : Inv st) :
    Good (terminalSample θ tb c i A st) (terminalSample θ tb c' i A st) (fun y => Inv y.1) := by
  unfold terminalSample
  dsimp only
  apply good_loopUntil (fun y : St × List (Rec T N) => Inv y.1) _ _ _ _ _ hst
  rintro x a - hx -
  apply good_bind (good_block _ _ _ hx)
  intro st hst
  apply good_bind (good_zeroRun _ _ _ _ hW _ _ hst)
  rintro ⟨st, z⟩ hst
  dsimp only
  apply good_ite
  · intro
    apply good_bind (good_terminalChart _ _ _ _ hst)
    rintro ⟨st, ch⟩ hst
    exact good_pure _ hst
  · intro; exact good_pure _ hst

/-- INTERNAL: `chooseScale` is equal on window-agreeing coins and preserves `Inv`. -/
theorem good_chooseScale [DecidableEq N] (θ : ℕ) (tb : Tables T N) (c c' : Coins (ℕ × ℕ))
    (i : ℕ) (hW : Agree c c' i θ) (smp : Samples T N) (A : N) (α ℓ : ℕ) (st : St)
    (hst : Inv st) :
    Good (chooseScale θ tb c i smp A α ℓ st) (chooseScale θ tb c' i smp A α ℓ st)
      (fun y => Inv y.1) := by
  unfold chooseScale
  dsimp only
  apply good_bind (good_blocks _ _ _ _ hst)
  intro st hst
  apply good_bind (Q1 := fun y : St × (ℕ → List (Occ T N)) => Inv y.1)
  · apply good_loopUntil (fun y : St × (ℕ → List (Occ T N)) => Inv y.1) _ _ _ _ _ hst
    rintro x e - hx -
    apply good_bind (good_block _ _ _ hx)
    intro st hst
    apply good_ite
    · intro
      apply good_loopUntil (fun y : St × (ℕ → List (Occ T N)) => Inv y.1) _ _ _ _ _ hst
      rintro x r1 - hx -
      apply good_loopUntil (fun y : St × (ℕ → List (Occ T N)) => Inv y.1) _ _ _ _ _ hx
      rintro x r2 - hx -
      apply good_bind (good_block _ _ _ hx)
      intro st hst
      apply good_bind (good_zeroRun _ _ _ _ hW _ _ hst)
      rintro ⟨st, z⟩ hst
      dsimp only
      apply good_bind (good_block _ _ _ hst)
      intro st hst
      exact good_pure _ hst
    · intro; exact good_pure _ hst
  intro b hb
  apply good_bind (Q1 := fun s : ScanSt => Inv s.st)
  · apply good_loopUntil (fun s : ScanSt => Inv s.st) _ _ _ _ _ hb
    rintro s j - hs -
    apply good_bind (good_block _ _ _ hs)
    intro st hst
    apply good_bind (Q1 := fun s : ScanSt => Inv s.st)
    · apply good_loopUntil (fun s : ScanSt => Inv s.st) _ _ _ _ _ hst
      rintro s o - hs -
      apply good_bind (good_block _ _ _ hs)
      intro st hst
      apply good_bind (good_memTest _ _ _ _ _ _ _ _ _ hst)
      rintro ⟨st, canon, tmp⟩ hst
      dsimp only
      apply good_bind (good_block _ _ _ hst)
      intro st hst
      exact good_pure _ hst
    · intro s hs
      apply good_ite
      · intro; exact good_pure _ hs
      · intro; exact good_pure _ hs
  · intro s hs
    exact good_pure _ hs

/-- INTERNAL: `sampleInternal` is equal on window-agreeing coins and preserves `Inv`. -/
theorem good_sampleInternal [DecidableEq N] (θ : ℕ) (tb : Tables T N) (c c' : Coins (ℕ × ℕ))
    (i : ℕ) (hW : Agree c c' i θ) (smp : Samples T N) (A : N) (α ℓ j : ℕ) (st : St)
    (hst : Inv st) :
    Good (sampleInternal θ tb c i smp A α ℓ j st) (sampleInternal θ tb c' i smp A α ℓ j st)
      (fun y => Inv y.1) := by
  unfold sampleInternal
  dsimp only
  apply good_loopUntil (fun y : St × List (Rec T N) => Inv y.1) _ _ _ _ _ hst
  rintro x e - hx -
  apply good_bind (good_block _ _ _ hx)
  intro st hst
  apply good_ite
  · intro
    apply good_loopUntil (fun y : St × List (Rec T N) => Inv y.1) _ _ _ _ _ hst
    rintro x r1 - hx -
    apply good_loopUntil (fun y : St × List (Rec T N) => Inv y.1) _ _ _ _ _ hx
    rintro x r2 - hx -
    apply good_bind (good_block _ _ _ hx)
    intro st hst
    apply good_bind (good_zeroRun _ _ _ _ hW _ _ hst)
    rintro ⟨st, z⟩ hst
    dsimp only
    apply good_ite
    · intro
      apply good_bind (good_memTest _ _ _ _ _ _ _ _ _ hst)
      rintro ⟨st, canon, tmp⟩ hst
      dsimp only
      apply good_ite
      · intro
        apply good_bind (good_storeChart _ _ _ _ hst)
        intro st hst
        exact good_pure _ hst
      · intro; exact good_pure _ hst
    · intro; exact good_pure _ hst
  · intro; exact good_pure _ hst

end Coins

section Core

variable {T N : Type}

/-- INTERNAL: one repetition is equal on window-agreeing coins and preserves `Inv`. -/
theorem good_repetition [DecidableEq T] [DecidableEq N] (θ : ℕ) (tb : Tables T N)
    (c c' : Coins (ℕ × ℕ)) (i : ℕ) (hW : Agree c c' i θ) (S : N) (st : St) (hst : Inv st) :
    Good (repetition θ tb c i S st) (repetition θ tb c' i S st) (fun y => Inv y.1) := by
  unfold repetition
  dsimp only
  apply good_bind (Q1 := fun y : St × Samples T N => Inv y.1)
  · apply good_loopUntil (fun y : St × Samples T N => Inv y.1) _ _ _ _ _ hst
    rintro x ℓ - hx -
    apply good_loopUntil (fun y : St × Samples T N => Inv y.1) _ _ _ _ _ hx
    rintro x α - hx -
    apply good_loopUntil (fun y : St × Samples T N => Inv y.1) _ _ _ _ _ hx
    rintro x A - hx -
    apply good_bind (good_block _ _ _ hx)
    intro st hst
    apply good_ite
    · intro
      apply good_ite
      · intro
        apply good_bind (good_terminalSample _ _ _ _ _ hW _ _ hst)
        rintro ⟨st, recs⟩ hst
        exact good_pure _ hst
      · intro
        apply good_bind (good_chooseScale _ _ _ _ _ hW _ _ _ _ _ hst)
        rintro ⟨st, j⟩ hst
        apply good_bind (good_sampleInternal _ _ _ _ _ hW _ _ _ _ _ _ hst)
        rintro ⟨st, recs⟩ hst
        exact good_pure _ hst
    · intro; exact good_pure _ hst
  intro x hx
  apply good_bind (good_block _ _ _ hx)
  intro st hst
  apply good_loopUntil (fun y : St × ℕ => Inv y.1) _ _ _ _ _ hst
  rintro y w - hy -
  apply good_bind (good_block _ _ _ hy)
  intro st hst
  exact good_pure _ hst

/-- INTERNAL: a bounded core reads only its own row of coins, and there only the
indices below its limit `tb.theta`; so two coin families agreeing on that window
give the *same* charged run (value, cost and space).
The budget check precedes every block,
and each random-bit trial is its own block. -/
theorem core_coin_window [DecidableEq T] [DecidableEq N] (tb : Tables T N)
    (c c' : Coins (ℕ × ℕ)) (i nr : ℕ) (S : N) (h : Agree c c' i tb.theta) :
    core tb c i nr S = core tb c' i nr S := by
  unfold core
  dsimp only
  refine (good_bind (Q1 := fun y : St × ℕ => Inv y.1) (Q2 := fun _ => True) ?_ ?_).1
  · apply good_loopUntil (fun y : St × ℕ => Inv y.1) _ _ _ _ _ (show Inv ⟨0, 0, false⟩ from Nat.le_refl 0)
    rintro x a - hx -
    apply good_bind (good_repetition _ _ _ _ _ h _ _ hx)
    rintro ⟨st, Y⟩ hst
    exact good_pure _ hst
  · intro x _
    exact ⟨rfl, trivial⟩

end Core

section Top

variable {T N : Type}

/-- INTERNAL: the shared setup records `θ = coreLimit g n n_r` in its tables; no later
setup pass touches the `theta` field.
This is the parameter-setting step (`ln:counter-parameters`). -/
theorem setup_theta [Fintype T] [Fintype N] [DecidableEq N] (G : CNFGrammar T N) (n nr : ℕ) :
    (setup G n nr).val.theta = coreLimit G.size n nr := by
  refine (?_ : Good (setup G n nr) (setup G n nr)
    (fun t => t.theta = coreLimit G.size n nr)).2
  unfold setup
  dsimp only
  apply good_bind (good_unitFold _ _)
  intro _ _
  apply good_bind (good_same _)
  intro _ _
  apply good_bind (good_same _)
  intro _ _
  apply good_bind (Q1 := fun t : Tables T N => t.theta = coreLimit G.size n nr)
  · apply good_foldl (fun t : Tables T N => t.theta = coreLimit G.size n nr) _ _ _ _ rfl
    intro t A _ ht
    apply good_bind (good_same _)
    intro _ _
    exact good_pure _ ht
  intro t ht
  apply good_bind (Q1 := fun t : Tables T N => t.theta = coreLimit G.size n nr)
  · apply good_foldl (fun t : Tables T N => t.theta = coreLimit G.size n nr) _ _ _ _ ht
    intro t ℓ _ ht
    apply good_foldl (fun t : Tables T N => t.theta = coreLimit G.size n nr) _ _ _ _ ht
    intro t r _ ht
    apply good_bind (good_same _)
    intro _ _
    exact good_pure _ ht
  intro t ht
  apply good_bind (Q1 := fun t : Tables T N => t.theta = coreLimit G.size n nr)
  · apply good_foldl (fun t : Tables T N => t.theta = coreLimit G.size n nr) _ _ _ _ ht
    intro t ℓ _ ht
    apply good_bind (good_same _)
    intro _ _
    exact good_pure _ ht
  intro t ht
  apply good_bind (Q1 := fun t : Tables T N => t.theta = coreLimit G.size n nr)
  · apply good_foldl (fun t : Tables T N => t.theta = coreLimit G.size n nr) _ _ _ _ ht
    intro t ℓ _ ht
    apply good_foldl (fun t : Tables T N => t.theta = coreLimit G.size n nr) _ _ _ _ ht
    intro t d _ ht
    apply good_bind (good_same _)
    intro _ _
    exact good_pure _ ht
  intro t ht
  apply good_foldl (fun t : Tables T N => t.theta = coreLimit G.size n nr) _ _ _ _ ht
  intro t A _ ht
  apply good_bind (good_same _)
  intro _ _
  exact good_pure _ ht

/-- INTERNAL: `repeatFor` only runs its body at indices below the count. -/
theorem repeatFor_congr_lt {α : Type} (f g : ℕ → α → Prog α) (ns : ℕ) (a : α)
    (h : ∀ i, i < ns → ∀ acc, f i acc = g i acc) :
    Charged.repeatFor f ns a = Charged.repeatFor g ns a := by
  unfold Charged.repeatFor
  refine (good_foldl (fun _ => True) _ _ _ _ trivial ?_).1
  intro acc j hj _
  exact ⟨h j (List.mem_range.mp hj) acc, trivial⟩

end Top

end CFG.Analysis.TapeWindow

/-- Proof-side owner for `CFG.countCFG_tape_window`; its statement is fixed by the proof charter.
INTERNAL: the coin-locality fact behind the independence of the `n_s` core outputs.
-/
theorem CFG.Analysis.countCFG_tape_window_proof {T N : Type} [Fintype T] [Fintype N] [DecidableEq T] [DecidableEq N] (G : CFG.CNFGrammar T N) (n nr ns : ℕ) (c c' : Arlib.Computation.Coins (ℕ × ℕ)) (h : ∀ i k, i < ns → k < CFG.Program.coreLimit G.size n nr → ((i, k) ∈ c.heads' ↔ (i, k) ∈ c'.heads')) : CFG.Program.countCFG G n nr ns c = CFG.Program.countCFG G n nr ns c' := by
  open CFG.Analysis.TapeWindow in
  unfold CFG.Program.countCFG
  refine bind_congr_at _ _ _ ?_
  have ht := setup_theta G n nr
  generalize (CFG.Program.setup G n nr).val = tb at ht ⊢
  refine bind_congr_at _ _ _ ?_
  split
  · rfl
  · rw [repeatFor_congr_lt _ (fun (i : ℕ) (acc : List ℕ) => do
        let num ← CFG.Program.core tb c' i nr G.start
        CFG.Model.Operations.chargeN .copyWord (4 * n)
        pure (acc ++ [num])) ns []
      (fun i hi acc => by
        rw [core_coin_window tb c c' i nr G.start (fun k hk => h i k hi (ht ▸ hk))])]

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `countCFG_tape_window_proof` via `core_coin_window`, `setup_theta`, `repeatFor_congr_lt` and a relational `Good` calculus with invariant `bit ≤ spent`
-/
