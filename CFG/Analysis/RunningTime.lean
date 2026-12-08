import CFG.Model.Prior
import CFG.Model.Run
import CFG.Meta.ModelClosure
import CFG.Interface.Encoding
import CFG.Interface.Pseudocode
import CFG.Interface.ProgramModel

/-!
# Worst-case running time of `countCFG`

The running-time half of `thm:main-new` uses
one constant `c = 2^32`, fixed before every
input, bounds `Charged.steps rate p` for **every** outcome `p` in the support of
`Run.cfgLaw G n ε δ` by `c · g² n⁵ ε⁻² log₂(δ⁻¹)`.  The bound is pathwise: after taking
the coin family `coins` with `p = countCFG G n n_r n_s coins`, nothing about the law of
the tape is used.

* **Per-core cap** (`core_steps_le`).  A small cost Hoare calculus `H w p Q` over the
  charged program, with potential `Wt θ st` (`spent`, or `θ − 12` after a refusal) and
  invariant `Ok θ st` (`spent + 16 ≤ θ` while running).  Every charge inside a core is
  behind `guard` (blocks and random-bit trials), so every subroutine preserves
  `Inv θ st w : Ok θ st ∧ w ≤ Wt θ st`; the exit (16 normally, 12 after a refusal)
  then lands at most at `θ`.  Requires `16 ≤ θ`, true for `θ = 2^29 g² n⁵ n_r`.
* **Setup** (`steps_setup_le`): at most `(3R + 2 + nR + n + n²)` tasks of `384(n+g)`.
* **Total** (`countCFG_steps_le`): setup + 4 + `n_s (θ + 64n)` + `256 n n_s`, which
  `total_le` bounds by `2^30 g² n⁵ n_r n_s`.
* **Parameters** (`params_le`): `n_r ≤ 2ε⁻²`, `n_s ≤ 2 ln δ⁻¹ / ln 2`.

`Prior` is not used: nothing here is borrowed.
-/

namespace CFG.Analysis.RunningTime

open Arlib.Computation (Charged Coins)
open CFG.Program
open CFG.Model.Operations

/-- INTERNAL: the potential of a bounded-core state: operations spent so far, or `θ − 12` once a check has refused (the abort exit still to pay is 12).
-/
def Wt (θ : ℕ) (st : St) : ℕ := if st.aborted then θ - 12 else st.spent

/-- INTERNAL: the budget invariant of a running bounded core: while not interrupted, the spent operations leave room for the 16-operation reserve.
-/
def Ok (θ : ℕ) (st : St) : Prop := st.aborted = false → st.spent + 16 ≤ θ

/-- INTERNAL: the loop invariant of the cost calculus: the state is `Ok` and the steps charged so far (`w`) are at most its potential. -/
def Inv (θ : ℕ) (st : St) (w : ℕ) : Prop := Ok θ st ∧ w ≤ Wt θ st

/-- INTERNAL: cost Hoare triple: having charged `w` steps before `p`, the value of `p` and the steps after it satisfy `Q`. -/
def H {α : Type} (w : ℕ) (p : Prog α) (Q : α → ℕ → Prop) : Prop :=
  Q p.val (w + Charged.steps rate p)

/-- INTERNAL: triple rule for `pure`. -/
theorem h_pure {α : Type} {Q : α → ℕ → Prop} (w : ℕ) (a : α) (h : Q a w) : H w (pure a) Q := by
  simpa [H] using h

/-- INTERNAL: triple rule for `>>=` (steps add). -/
theorem h_bind {α β : Type} {w : ℕ} {p : Prog α} {f : α → Prog β} {Q1 : α → ℕ → Prop}
    {Q2 : β → ℕ → Prop} (hp : H w p Q1) (hf : ∀ a w', Q1 a w' → H w' (f a) Q2) :
    H w (p >>= f) Q2 := by
  have := hf _ _ hp
  simp only [H, Charged.steps_bind, Charged.val_bind] at this ⊢
  simpa [Nat.add_assoc] using this

/-- INTERNAL: triple rule for `if`. -/
theorem h_ite {α : Type} {c : Prop} [Decidable c] {w : ℕ} {a b : Prog α} {Q : α → ℕ → Prop}
    (h1 : c → H w a Q) (h2 : ¬ c → H w b Q) : H w (if c then a else b) Q := by
  by_cases hc : c
  · simpa [hc] using h1 hc
  · simpa [hc] using h2 hc

/-- INTERNAL: one unrolling of `Charged.foldl` as a bind. -/
theorem foldl_cons_bind {α β : Type} (f : β → α → Prog β) (a : α) (l : List α) (b : β) :
    Charged.foldl f (a :: l) b = f b a >>= fun b' => Charged.foldl f l b' := rfl

/-- INTERNAL: triple rule for `Charged.foldl` with a loop invariant. -/
theorem h_foldl {α β : Type} (Q : β → ℕ → Prop) (f : β → α → Prog β) :
    ∀ (l : List α) (b : β) (w : ℕ), Q b w → (∀ b a w, Q b w → H w (f b a) Q) →
    H w (Charged.foldl f l b) Q := by
  intro l
  induction l with
  | nil => intro b w hb _; simpa [H, Charged.steps] using hb
  | cons a l ih =>
    intro b w hb h
    rw [foldl_cons_bind]
    exact h_bind (h b a w hb) (fun b' w' hb' => ih b' w' hb' h)

/-- INTERNAL: value and steps of a `foldlWhile` whose first body returns `none`. -/
theorem foldlWhile_cons_none {α β : Type} (f : β → α → Prog (Option β)) (a : α) (l : List α)
    (b : β) (h : (f b a).val = none) :
    (Charged.foldlWhile f (a :: l) b).val = b ∧
    Charged.steps rate (Charged.foldlWhile f (a :: l) b) = Charged.steps rate (f b a) := by
  simp only [Charged.val] at h
  simp [Charged.foldlWhile, Charged.val, Charged.steps, Charged.cost, h]

/-- INTERNAL: value and steps of a `foldlWhile` whose first body returns `some`. -/
theorem foldlWhile_cons_some {α β : Type} (f : β → α → Prog (Option β)) (a : α) (l : List α)
    (b b' : β) (h : (f b a).val = some b') :
    (Charged.foldlWhile f (a :: l) b).val = (Charged.foldlWhile f l b').val ∧
    Charged.steps rate (Charged.foldlWhile f (a :: l) b) =
      Charged.steps rate (f b a) + Charged.steps rate (Charged.foldlWhile f l b') := by
  simp only [Charged.val] at h
  simp [Charged.foldlWhile, Charged.val, Charged.steps, Charged.cost, h]

/-- INTERNAL: triple rule for `Charged.foldlWhile` with a loop invariant. -/
theorem h_foldlWhile {α β : Type} (Q : β → ℕ → Prop) (f : β → α → Prog (Option β)) :
    ∀ (l : List α) (b : β) (w : ℕ), Q b w →
    (∀ b a w, Q b w → H w (f b a) (fun o w' => match o with | none => Q b w' | some b' => Q b' w')) →
    H w (Charged.foldlWhile f l b) Q := by
  intro l
  induction l with
  | nil => intro b w hb _; simpa [H, Charged.steps] using hb
  | cons a l ih =>
    intro b w hb h
    have h1 := h b a w hb
    unfold H at h1 ⊢
    cases hv : (f b a).val with
    | none =>
      obtain ⟨e1, e2⟩ := foldlWhile_cons_none f a l b hv
      rw [hv] at h1
      rw [e1, e2]; exact h1
    | some b' =>
      obtain ⟨e1, e2⟩ := foldlWhile_cons_some f a l b b' hv
      rw [hv] at h1
      have := ih b' _ h1 h
      unfold H at this
      rw [e1, e2, ← Nat.add_assoc]; exact this


/-- INTERNAL: triple rule for `Program.loopUntil` with a loop invariant. -/
theorem h_loopUntil {α β : Type} (Q : β → ℕ → Prop) (stop : β → Bool) (f : β → α → Prog β)
    (l : List α) (b : β) (w : ℕ) (hb : Q b w)
    (h : ∀ b a w, Q b w → stop b = false → H w (f b a) Q) :
    H w (loopUntil stop f l b) Q := by
  unfold loopUntil
  apply h_foldlWhile Q _ l b w hb
  intro b a w hb
  by_cases hs : stop b = true
  · simp only [hs, ite_true]; simpa [H] using hb
  · have hs' : stop b = false := by simpa using hs
    simp only [hs', Bool.false_eq_true, ite_false]
    have := h b a w hb hs'
    simpa [H] using this

/-- INTERNAL: the check-and-deduct keeps `Inv`, and when it lets a block of body cost `c` through, `c` more steps still fit under the potential.
-/
theorem h_guard (θ c : ℕ) (st : St) (w : ℕ) (h : Inv θ st w) :
    H w (Program.guard θ c st) (fun st' w' => Ok θ st' ∧ w' ≤ Wt θ st' ∧
      (st'.aborted = false → w' + c ≤ Wt θ st')) := by
  obtain ⟨hok, hw⟩ := h
  unfold Program.guard
  by_cases ha : st.aborted = true
  · simp only [ha, ite_true]
    refine h_pure _ _ ⟨hok, hw, fun h' => by simp [ha] at h'⟩
  · have ha' : st.aborted = false := by simpa using ha
    simp only [ha', Bool.false_eq_true, ite_false]
    have hs := hok ha'
    simp only [Wt, ha', Bool.false_eq_true, ite_false] at hw
    unfold budgetCheck
    apply h_bind (Q1 := fun ok w' => ok = decide (st.spent + opCost .budgetCheck + c + reserve ≤ θ) ∧ w' = w + 4)
    · simp [H, rate, opCost]
    rintro ok w' ⟨rfl, rfl⟩
    by_cases hc : st.spent + opCost .budgetCheck + c + reserve ≤ θ
    · simp only [hc, decide_true, ite_true]
      apply h_pure
      simp only [opCost, reserve] at hc
      refine ⟨fun _ => by simp only [opCost]; omega, ?_, fun _ => ?_⟩ <;>
        simp [Wt, opCost] <;> omega
    · simp only [hc, decide_false, Bool.false_eq_true, ite_false]
      apply h_pure
      refine ⟨fun h' => by simp at h', ?_, fun h' => by simp at h'⟩
      simp [Wt]; omega


/-- INTERNAL: a block's charging fold costs exactly `bodyCost`. -/
theorem steps_charges (ops : List (Op × ℕ)) :
    Charged.steps rate (Charged.foldl (fun (_ : Unit) (p : Op × ℕ) => chargeN p.1 p.2) ops ()) =
      bodyCost ops := by
  induction ops with
  | nil => simp [Charged.steps, bodyCost]
  | cons p ops ih =>
    rw [foldl_cons_bind, Charged.steps_bind, ih]
    simp [chargeN, bodyCost, rate]

/-- INTERNAL: a guarded block preserves `Inv`. -/
theorem h_block (θ : ℕ) (ops : List (Op × ℕ)) (st : St) (w : ℕ) (h : Inv θ st w) :
    H w (block θ ops st) (fun st' w' => Inv θ st' w') := by
  unfold block
  apply h_bind (h_guard θ _ st w h)
  rintro st' w' ⟨hok, hw, hc⟩
  apply h_ite
  · intro _; exact h_pure _ _ ⟨hok, hw⟩
  · intro hab
    have hab' : st'.aborted = false := by simpa using hab
    apply h_bind (Q1 := fun _ w'' => w'' = w' + bodyCost ops)
    · simp [H, steps_charges]
    rintro _ w'' rfl
    exact h_pure _ _ ⟨hok, hc hab'⟩

/-- INTERNAL: a random-bit trial (its own guarded block) preserves `Inv`.
-/
theorem h_bitTrial (θ : ℕ) (coins : Coins (ℕ × ℕ)) (i : ℕ) (st : St) (w : ℕ) (h : Inv θ st w) :
    H w (bitTrial θ coins i st) (fun x w' => Inv θ x.1 w') := by
  unfold bitTrial
  apply h_bind (h_guard θ _ st w h)
  rintro st' w' ⟨hok, hw, hc⟩
  apply h_ite
  · intro _; exact h_pure _ _ ⟨hok, hw⟩
  · intro hab
    have hab' : st'.aborted = false := by simpa using hab
    apply h_bind (Q1 := fun _ w'' => w'' = w' + (opCost .bitControl + opCost (.rand .flip)))
    · simp [H, drawBit, charge, Coins.flip, rate]
    rintro _ w'' rfl
    refine h_pure _ _ ⟨fun _ => hok hab', ?_⟩
    have := hc hab'
    simpa [Wt, hab'] using this

/-- INTERNAL: `zeroRun` preserves `Inv`. -/
theorem h_zeroRun (θ : ℕ) (coins : Coins (ℕ × ℕ)) (i m : ℕ) (st : St) (w : ℕ) (h : Inv θ st w) :
    H w (zeroRun θ coins i m st) (fun x w' => Inv θ x.1 w') := by
  unfold zeroRun
  apply h_bind (Q1 := fun x w' => Inv θ x.1 w')
  · apply h_loopUntil (fun (x : St × ℕ × Bool) w' => Inv θ x.1 w') _ _ _ _ _ h
    rintro ⟨s, z, b⟩ a w hs -
    apply h_bind (h_bitTrial θ coins i s w hs)
    rintro ⟨s', b'⟩ w' hs'
    exact h_pure _ _ hs'
  · intro x w' hx; exact h_pure _ _ hx


section CoinFree

variable {T N : Type}

/-- INTERNAL: a fold of guarded blocks preserves `Inv`. -/
theorem h_blocks {α : Type} (θ : ℕ) (ops : List (Op × ℕ)) (l : List α) (st : St) (w : ℕ)
    (h : Inv θ st w) :
    H w (Charged.foldl (fun (st : St) (_ : α) => block θ ops st) l st) (fun st w => Inv θ st w) :=
  h_foldl _ _ l st w h (fun b _ w hb => h_block θ ops b w hb)

/-- INTERNAL: `fillCell` preserves `Inv`. -/
theorem h_fillCell [DecidableEq N] (θ : ℕ) (tb : Tables T N) (r1 r2 : Rec T N) (k : ℕ)
    (x : St × Chart N) (i j : ℕ) (w : ℕ) (hx : Inv θ x.1 w) :
    H w (fillCell θ tb r1 r2 k x i j) (fun y w => Inv θ y.1 w) := by
  unfold fillCell
  apply h_bind (h_block _ _ _ _ hx)
  intro st w hst
  apply h_bind (h_blocks _ _ _ _ _ hst)
  intro st w hst
  apply h_foldl (fun (y : St × Chart N) w => Inv θ y.1 w) _ _ _ _ hst
  rintro ⟨s, ch⟩ ρ w hs
  apply h_bind (h_block _ _ _ _ hs)
  intro st w hst
  apply h_ite
  · intro; exact h_pure _ _ hst
  · intro
    apply h_bind (Q1 := fun (z : St × Bool) w => Inv θ z.1 w)
    · apply h_loopUntil (fun (z : St × Bool) w => Inv θ z.1 w) _ _ _ _ _ hst
      rintro ⟨s, bb⟩ a w hs -
      apply h_bind (h_block _ _ _ _ hs)
      intro st w hst; exact h_pure _ _ hst
    · intro z w hz; exact h_pure _ _ hz

/-- INTERNAL: `fillCols` preserves `Inv`. -/
theorem h_fillCols [DecidableEq N] (θ : ℕ) (tb : Tables T N) (r1 r2 : Rec T N)
    (k upto : ℕ) (x : St × Chart N × ℕ) (w : ℕ) (hx : Inv θ x.1 w) :
    H w (fillCols θ tb r1 r2 k upto x) (fun y w => Inv θ y.1 w) := by
  unfold fillCols
  apply h_bind (Q1 := fun (y : St × Chart N) w => Inv θ y.1 w)
  · apply h_loopUntil (fun (y : St × Chart N) w => Inv θ y.1 w) _ _ _ _ _ hx
    rintro y j w hy -
    apply h_loopUntil (fun (y : St × Chart N) w => Inv θ y.1 w) _ _ _ _ _ hy
    rintro y i w hy -
    exact h_fillCell _ _ _ _ _ _ _ _ _ hy
  · intro y w hy; exact h_pure _ _ hy

/-- INTERNAL: `fillRows` preserves `Inv`. -/
theorem h_fillRows [DecidableEq N] (θ : ℕ) (tb : Tables T N) (r1 r2 : Rec T N)
    (k ℓ downto : ℕ) (x : St × Chart N × ℕ) (w : ℕ) (hx : Inv θ x.1 w) :
    H w (fillRows θ tb r1 r2 k ℓ downto x) (fun y w => Inv θ y.1 w) := by
  unfold fillRows
  apply h_bind (Q1 := fun (y : St × Chart N) w => Inv θ y.1 w)
  · apply h_loopUntil (fun (y : St × Chart N) w => Inv θ y.1 w) _ _ _ _ _ hx
    rintro y j w hy -
    apply h_loopUntil (fun (y : St × Chart N) w => Inv θ y.1 w) _ _ _ _ _ hy
    rintro y i w hy -
    exact h_fillCell _ _ _ _ _ _ _ _ _ hy
  · intro y w hy; exact h_pure _ _ hy

/-- INTERNAL: `testRules` preserves `Inv`. -/
theorem h_testRules (θ : ℕ) (r1 r2 : Rec T N) (k ℓ : ℕ) (temp : Chart N) (k' : ℕ)
    (rules : List (BinRule N)) (st : St) (w : ℕ) (hst : Inv θ st w) :
    H w (testRules θ r1 r2 k ℓ temp k' rules st) (fun y w => Inv θ y.1 w) := by
  unfold testRules
  apply h_loopUntil (fun (z : St × Bool) w => Inv θ z.1 w) _ _ _ _ _ hst
  rintro ⟨s, bb⟩ a w hs -
  apply h_bind (h_block _ _ _ _ hs)
  intro st w hst; exact h_pure _ _ hst

/-- INTERNAL: the membership test `memTest` preserves `Inv`. -/
theorem h_memTest [DecidableEq N] (θ : ℕ) (tb : Tables T N) (A : N) (ℓ : ℕ)
    (ρ : BinRule N) (k : ℕ) (r1 r2 : Rec T N) (st : St) (w : ℕ) (hst : Inv θ st w) :
    H w (memTest θ tb A ℓ ρ k r1 r2 st) (fun y w => Inv θ y.1 w) := by
  unfold memTest
  dsimp only
  apply h_bind (h_block _ _ _ _ hst)
  intro st w hst
  apply h_bind (h_blocks _ _ _ _ _ hst)
  intro st w hst
  apply h_bind (h_testRules _ _ _ _ _ _ _ _ _ _ hst)
  intro a w ha
  apply h_ite
  · intro; exact h_pure _ _ ha
  intro
  apply h_bind (Q1 := fun (x : TestSt N) w => Inv θ x.st w)
  · apply h_loopUntil (fun (x : TestSt N) w => Inv θ x.st w) _ _ _ _ _ ha
    rintro x k' w hx -
    apply h_ite
    · intro
      apply h_bind (h_fillCols _ _ _ _ _ _ _ _ hx)
      intro y w hy
      apply h_bind (h_block _ _ _ _ hy)
      intro st w hst
      apply h_bind (h_testRules _ _ _ _ _ _ _ _ _ _ hst)
      intro z w hz
      exact h_pure _ _ hz
    · intro
      apply h_bind (h_fillRows _ _ _ _ _ _ _ _ _ hx)
      intro y w hy
      apply h_bind (h_block _ _ _ _ hy)
      intro st w hst
      apply h_bind (h_testRules _ _ _ _ _ _ _ _ _ _ hst)
      intro z w hz
      exact h_pure _ _ hz
  intro x1 w hx1
  apply h_ite
  · intro; exact h_pure _ _ hx1
  intro
  apply h_ite
  · intro
    apply h_bind (h_fillCols _ _ _ _ _ _ _ _ hx1)
    intro y w hy
    apply h_bind (Q1 := fun (x : TestSt N) w => Inv θ x.st w)
    · apply h_loopUntil (fun (x : TestSt N) w => Inv θ x.st w) _ _ _ _ _ hy
      rintro x k' w hx -
      apply h_bind (h_block _ _ _ _ hx)
      intro st w hst
      apply h_bind (h_testRules _ _ _ _ _ _ _ _ _ _ hst)
      intro z w hz
      exact h_pure _ _ hz
    · intro x2 w hx2; exact h_pure _ _ hx2
  · intro
    apply h_bind (h_fillRows _ _ _ _ _ _ _ _ _ hx1)
    intro y w hy
    apply h_bind (Q1 := fun (x : TestSt N) w => Inv θ x.st w)
    · apply h_loopUntil (fun (x : TestSt N) w => Inv θ x.st w) _ _ _ _ _ hy
      rintro x k' w hx -
      apply h_bind (h_block _ _ _ _ hx)
      intro st w hst
      apply h_bind (h_testRules _ _ _ _ _ _ _ _ _ _ hst)
      intro z w hz
      exact h_pure _ _ hz
    · intro x2 w hx2; exact h_pure _ _ hx2

/-- INTERNAL: `storeChart` preserves `Inv`. -/
theorem h_storeChart (θ : ℕ) (tb : Tables T N) (ℓ : ℕ) (st : St) (w : ℕ) (hst : Inv θ st w) :
    H w (storeChart θ tb ℓ st) (fun st w => Inv θ st w) := by
  unfold storeChart
  dsimp only
  apply h_bind (Q1 := fun st w => Inv θ st w)
  · apply h_loopUntil (fun st w => Inv θ st w) _ _ _ _ _ hst
    rintro s a w hs -
    apply h_bind (h_block _ _ _ _ hs)
    intro st w hst
    exact h_blocks _ _ _ _ _ hst
  · intro st w hst
    exact h_blocks _ _ _ _ _ hst

/-- INTERNAL: `terminalChart` preserves `Inv`. -/
theorem h_terminalChart [DecidableEq T] (θ : ℕ) (tb : Tables T N) (a : T) (st : St) (w : ℕ)
    (hst : Inv θ st w) :
    H w (terminalChart θ tb a st) (fun y w => Inv θ y.1 w) := by
  unfold terminalChart
  apply h_bind (h_blocks _ _ _ _ _ hst)
  intro st w hst
  apply h_bind (h_blocks _ _ _ _ _ hst)
  intro st w hst
  exact h_pure _ _ hst

end CoinFree


section Coins

variable {T N : Type}

/-- INTERNAL: `terminalSample` preserves `Inv`. -/
theorem h_terminalSample [DecidableEq T] (θ : ℕ) (tb : Tables T N) (c : Coins (ℕ × ℕ))
    (i : ℕ) (A : N) (st : St) (w : ℕ) (hst : Inv θ st w) :
    H w (terminalSample θ tb c i A st) (fun y w => Inv θ y.1 w) := by
  unfold terminalSample
  dsimp only
  apply h_loopUntil (fun (y : St × List (Rec T N)) w => Inv θ y.1 w) _ _ _ _ _ hst
  rintro x a w hx -
  apply h_bind (h_block _ _ _ _ hx)
  intro st w hst
  apply h_bind (h_zeroRun _ _ _ _ _ _ hst)
  rintro ⟨st, z⟩ w hst
  dsimp only
  apply h_ite
  · intro
    apply h_bind (h_terminalChart _ _ _ _ _ hst)
    rintro ⟨st, ch⟩ w hst
    exact h_pure _ _ hst
  · intro; exact h_pure _ _ hst

/-- INTERNAL: `chooseScale` preserves `Inv`. -/
theorem h_chooseScale [DecidableEq N] (θ : ℕ) (tb : Tables T N) (c : Coins (ℕ × ℕ))
    (i : ℕ) (smp : Samples T N) (A : N) (α ℓ : ℕ) (st : St) (w : ℕ) (hst : Inv θ st w) :
    H w (chooseScale θ tb c i smp A α ℓ st) (fun y w => Inv θ y.1 w) := by
  unfold chooseScale
  dsimp only
  apply h_bind (h_blocks _ _ _ _ _ hst)
  intro st w hst
  apply h_bind (Q1 := fun (y : St × (ℕ → List (Occ T N))) w => Inv θ y.1 w)
  · apply h_loopUntil (fun (y : St × (ℕ → List (Occ T N))) w => Inv θ y.1 w) _ _ _ _ _ hst
    rintro x e w hx -
    apply h_bind (h_block _ _ _ _ hx)
    intro st w hst
    apply h_ite
    · intro
      apply h_loopUntil (fun (y : St × (ℕ → List (Occ T N))) w => Inv θ y.1 w) _ _ _ _ _ hst
      rintro x r1 w hx -
      apply h_loopUntil (fun (y : St × (ℕ → List (Occ T N))) w => Inv θ y.1 w) _ _ _ _ _ hx
      rintro x r2 w hx -
      apply h_bind (h_block _ _ _ _ hx)
      intro st w hst
      apply h_bind (h_zeroRun _ _ _ _ _ _ hst)
      rintro ⟨st, z⟩ w hst
      dsimp only
      apply h_bind (h_block _ _ _ _ hst)
      intro st w hst
      exact h_pure _ _ hst
    · intro; exact h_pure _ _ hst
  intro b w hb
  apply h_bind (Q1 := fun (s : ScanSt) w => Inv θ s.st w)
  · apply h_loopUntil (fun (s : ScanSt) w => Inv θ s.st w) _ _ _ _ _ hb
    rintro s j w hs -
    apply h_bind (h_block _ _ _ _ hs)
    intro st w hst
    apply h_bind (Q1 := fun (s : ScanSt) w => Inv θ s.st w)
    · apply h_loopUntil (fun (s : ScanSt) w => Inv θ s.st w) _ _ _ _ _ hst
      rintro s o w hs -
      apply h_bind (h_block _ _ _ _ hs)
      intro st w hst
      apply h_bind (h_memTest _ _ _ _ _ _ _ _ _ _ hst)
      rintro ⟨st, canon, tmp⟩ w hst
      dsimp only
      apply h_bind (h_block _ _ _ _ hst)
      intro st w hst
      exact h_pure _ _ hst
    · intro s w hs
      apply h_ite
      · intro; exact h_pure _ _ hs
      · intro; exact h_pure _ _ hs
  · intro s w hs
    exact h_pure _ _ hs

/-- INTERNAL: `sampleInternal` preserves `Inv`. -/
theorem h_sampleInternal [DecidableEq N] (θ : ℕ) (tb : Tables T N) (c : Coins (ℕ × ℕ))
    (i : ℕ) (smp : Samples T N) (A : N) (α ℓ j : ℕ) (st : St) (w : ℕ) (hst : Inv θ st w) :
    H w (sampleInternal θ tb c i smp A α ℓ j st) (fun y w => Inv θ y.1 w) := by
  unfold sampleInternal
  dsimp only
  apply h_loopUntil (fun (y : St × List (Rec T N)) w => Inv θ y.1 w) _ _ _ _ _ hst
  rintro x e w hx -
  apply h_bind (h_block _ _ _ _ hx)
  intro st w hst
  apply h_ite
  · intro
    apply h_loopUntil (fun (y : St × List (Rec T N)) w => Inv θ y.1 w) _ _ _ _ _ hst
    rintro x r1 w hx -
    apply h_loopUntil (fun (y : St × List (Rec T N)) w => Inv θ y.1 w) _ _ _ _ _ hx
    rintro x r2 w hx -
    apply h_bind (h_block _ _ _ _ hx)
    intro st w hst
    apply h_bind (h_zeroRun _ _ _ _ _ _ hst)
    rintro ⟨st, z⟩ w hst
    dsimp only
    apply h_ite
    · intro
      apply h_bind (h_memTest _ _ _ _ _ _ _ _ _ _ hst)
      rintro ⟨st, canon, tmp⟩ w hst
      dsimp only
      apply h_ite
      · intro
        apply h_bind (h_storeChart _ _ _ _ _ hst)
        intro st w hst
        exact h_pure _ _ hst
      · intro; exact h_pure _ _ hst
    · intro; exact h_pure _ _ hst
  · intro; exact h_pure _ _ hst

/-- INTERNAL: one repetition preserves `Inv`. -/
theorem h_repetition [DecidableEq T] [DecidableEq N] (θ : ℕ) (tb : Tables T N)
    (c : Coins (ℕ × ℕ)) (i : ℕ) (S : N) (st : St) (w : ℕ) (hst : Inv θ st w) :
    H w (repetition θ tb c i S st) (fun y w => Inv θ y.1 w) := by
  unfold repetition
  dsimp only
  apply h_bind (Q1 := fun (y : St × Samples T N) w => Inv θ y.1 w)
  · apply h_loopUntil (fun (y : St × Samples T N) w => Inv θ y.1 w) _ _ _ _ _ hst
    rintro x ℓ w hx -
    apply h_loopUntil (fun (y : St × Samples T N) w => Inv θ y.1 w) _ _ _ _ _ hx
    rintro x α w hx -
    apply h_loopUntil (fun (y : St × Samples T N) w => Inv θ y.1 w) _ _ _ _ _ hx
    rintro x A w hx -
    apply h_bind (h_block _ _ _ _ hx)
    intro st w hst
    apply h_ite
    · intro
      apply h_ite
      · intro
        apply h_bind (h_terminalSample _ _ _ _ _ _ _ hst)
        rintro ⟨st, recs⟩ w hst
        exact h_pure _ _ hst
      · intro
        apply h_bind (h_chooseScale _ _ _ _ _ _ _ _ _ _ hst)
        rintro ⟨st, j⟩ w hst
        apply h_bind (h_sampleInternal _ _ _ _ _ _ _ _ _ _ _ hst)
        rintro ⟨st, recs⟩ w hst
        exact h_pure _ _ hst
    · intro; exact h_pure _ _ hst
  intro x w hx
  apply h_bind (h_block _ _ _ _ hx)
  intro st w hst
  apply h_loopUntil (fun (y : St × ℕ) w => Inv θ y.1 w) _ _ _ _ _ hst
  rintro y a w hy -
  apply h_bind (h_block _ _ _ _ hy)
  intro st w hst
  exact h_pure _ _ hst

/-- "each core uses at most θ operations": on every coin outcome a bounded core is charged at most its limit `θ = tb.theta`, checks, bit trials and the reserve included. -/
theorem core_steps_le [DecidableEq T] [DecidableEq N] (tb : Tables T N) (c : Coins (ℕ × ℕ))
    (i nr : ℕ) (S : N) (hθ : 16 ≤ tb.theta) :
    Charged.steps rate (core tb c i nr S) ≤ tb.theta := by
  have key : H 0 (core tb c i nr S) (fun _ w => w ≤ tb.theta) := by
    unfold core
    dsimp only
    apply h_bind (Q1 := fun (y : St × ℕ) w => Inv tb.theta y.1 w)
    · apply h_loopUntil (fun (y : St × ℕ) w => Inv tb.theta y.1 w) _ _ _ _ _
        ⟨fun _ => by simpa using hθ, by simp [Wt]⟩
      rintro x a w hx -
      apply h_bind (h_repetition _ _ _ _ _ _ _ hx)
      rintro ⟨st, Y⟩ w hst
      exact h_pure _ _ hst
    · rintro ⟨st, Y⟩ w ⟨hok, hw⟩
      dsimp only at hok hw ⊢
      apply h_ite
      · intro hab
        apply h_bind (Q1 := fun _ w' => w' = w + 12)
        · simp [H, charge, rate, opCost]
        rintro _ w' rfl
        apply h_pure
        simp only [Wt, hab, ite_true] at hw
        omega
      · intro hab
        have hab' : st.aborted = false := by simpa using hab
        apply h_bind (Q1 := fun _ w' => w' = w + 16)
        · simp [H, charge, rate, opCost]
        rintro _ w' rfl
        apply h_pure
        have := hok hab'
        simp only [Wt, hab', Bool.false_eq_true, ite_false] at hw
        omega
  simpa [H] using key

end Coins


section Top

variable {T N : Type}

/-- INTERNAL: the trivial triple. -/
theorem h_any {α : Type} (w : ℕ) (p : Prog α) : H w p (fun _ _ => True) := trivial

/-- INTERNAL: the shared setup records `θ = coreLimit g n n_r` in its tables.
-/
theorem setup_theta' [Fintype T] [Fintype N] [DecidableEq N] (G : CNFGrammar T N) (n nr : ℕ) :
    (setup G n nr).val.theta = coreLimit G.size n nr := by
  have key : H 0 (setup G n nr) (fun t _ => t.theta = coreLimit G.size n nr) := by
    unfold setup
    dsimp only
    apply h_bind (h_any _ _)
    intro _ _ _
    apply h_bind (h_any _ _)
    intro _ _ _
    apply h_bind (h_any _ _)
    intro _ _ _
    apply h_bind (Q1 := fun (t : Tables T N) _ => t.theta = coreLimit G.size n nr)
    · apply h_foldl (fun (t : Tables T N) _ => t.theta = coreLimit G.size n nr) _ _ _ _ rfl
      intro t A _ ht
      apply h_bind (h_any _ _)
      intro _ _ _
      exact h_pure _ _ ht
    intro t _ ht
    apply h_bind (Q1 := fun (t : Tables T N) _ => t.theta = coreLimit G.size n nr)
    · apply h_foldl (fun (t : Tables T N) _ => t.theta = coreLimit G.size n nr) _ _ _ _ ht
      intro t ℓ _ ht
      apply h_foldl (fun (t : Tables T N) _ => t.theta = coreLimit G.size n nr) _ _ _ _ ht
      intro t r _ ht
      apply h_bind (h_any _ _)
      intro _ _ _
      exact h_pure _ _ ht
    intro t _ ht
    apply h_bind (Q1 := fun (t : Tables T N) _ => t.theta = coreLimit G.size n nr)
    · apply h_foldl (fun (t : Tables T N) _ => t.theta = coreLimit G.size n nr) _ _ _ _ ht
      intro t ℓ _ ht
      apply h_bind (h_any _ _)
      intro _ _ _
      exact h_pure _ _ ht
    intro t _ ht
    apply h_bind (Q1 := fun (t : Tables T N) _ => t.theta = coreLimit G.size n nr)
    · apply h_foldl (fun (t : Tables T N) _ => t.theta = coreLimit G.size n nr) _ _ _ _ ht
      intro t ℓ _ ht
      apply h_foldl (fun (t : Tables T N) _ => t.theta = coreLimit G.size n nr) _ _ _ _ ht
      intro t d _ ht
      apply h_bind (h_any _ _)
      intro _ _ _
      exact h_pure _ _ ht
    intro t _ ht
    apply h_foldl (fun (t : Tables T N) _ => t.theta = coreLimit G.size n nr) _ _ _ _ ht
    intro t A _ ht
    apply h_bind (h_any _ _)
    intro _ _ _
    exact h_pure _ _ ht
  exact key

/-- INTERNAL: a fold costs at most its length times a bound on the steps of its body at members of the list. -/
theorem steps_foldl_le_mem {α β : Type} (f : β → α → Prog β) (k : ℕ) :
    ∀ (l : List α) (b : β), (∀ b a, a ∈ l → Charged.steps rate (f b a) ≤ k) →
    Charged.steps rate (Charged.foldl f l b) ≤ l.length * k := by
  intro l
  induction l with
  | nil => intro b _; simp [Charged.steps]
  | cons a l ih =>
    intro b h
    rw [foldl_cons_bind, Charged.steps_bind]
    have h1 := h b a (by simp)
    have h2 := ih (f b a).val (fun b a' ha' => h b a' (by simp [ha']))
    simp only [List.length_cons]
    nlinarith

/-- INTERNAL: one setup task of `u` units costs `384 u`. -/
theorem steps_setupTask (u : ℕ) : Charged.steps rate (setupTask u) = 384 * u := by
  simp [setupTask, chargeN, rate, opCost]

/-- the shared tables take `O(gn³)` tasks of `O(n+g)` operations; here at most `(3R + 2 + nR + n + n²)` tasks of `384(n+g)` operations each. -/
theorem steps_setup_le [Fintype T] [Fintype N] [DecidableEq N] (G : CNFGrammar T N) (n nr : ℕ) :
    Charged.steps rate (setup G n nr) ≤
      (3 * G.rules.length + 2 + n * G.rules.length + n + n * n) * (384 * (n + G.size)) := by
  set k := 384 * (n + G.size) with hk
  set R := G.rules.length with hR
  have hhd : ((G.rules.map CNFRule.head).dedup).length ≤ R := by
    have := (List.dedup_sublist (G.rules.map CNFRule.head)).length_le
    simpa [hR] using this
  unfold setup
  simp only [Charged.steps_bind, steps_setupTask]
  have t1 := steps_foldl_le_mem (fun (_ : Unit) (_ : CNFRule T N) => setupTask (n + G.size)) k
    G.rules () (fun _ _ _ => by simp [steps_setupTask, hk])
  refine le_trans (add_le_add t1 (add_le_add le_rfl (add_le_add le_rfl
    (add_le_add (steps_foldl_le_mem _ k _ _ ?h4)
    (add_le_add (steps_foldl_le_mem _ (R * k) _ _ ?h5)
    (add_le_add (steps_foldl_le_mem _ k _ _ ?h6)
    (add_le_add (steps_foldl_le_mem _ (n * k) _ _ ?h7)
      (steps_foldl_le_mem _ k _ _ ?h8)))))))) ?fin
  case h4 => intro b a _; simp [steps_setupTask, hk]
  case h5 =>
    intro b ℓ _
    exact steps_foldl_le_mem _ k _ _ (fun _ _ _ => by simp [steps_setupTask, hk])
  case h6 => intro b a _; simp [steps_setupTask, hk]
  case h7 =>
    intro b ℓ hℓ
    refine le_trans (steps_foldl_le_mem _ k _ _ (fun _ _ _ => by simp [steps_setupTask, hk])) ?_
    simp only [List.length_range']
    have : ℓ < 2 + (n - 1) := (List.mem_range'_1.mp hℓ).2
    exact Nat.mul_le_mul_right _ (by omega)
  case h8 => intro b a _; simp [steps_setupTask, hk]
  case fin =>
    simp only [List.length_range']
    have hn1 : n - 1 ≤ n := Nat.sub_le n 1
    have a1 := Nat.mul_le_mul_right k hhd
    have a2 := Nat.mul_le_mul_right (n * k) hn1
    nlinarith


/-- INTERNAL: a fold that appends one element per step produces a list of the expected length. -/
theorem foldl_append_length {α : Type} (g : List ℕ → α → Prog (List ℕ))
    (hg : ∀ b a, ∃ x, (g b a).val = b ++ [x]) :
    ∀ (l : List α) (b : List ℕ), (Charged.foldl g l b).val.length = b.length + l.length := by
  intro l
  induction l with
  | nil => intro b; simp
  | cons a l ih =>
    intro b
    rw [Charged.val_foldl_cons, ih]
    obtain ⟨x, hx⟩ := hg b a
    rw [hx]; simp; omega

/-- the total `O(n_sθ + g²n⁵ + n n_s)`: setup, the Line-2 test, `n_s` cores of at most `θ` each with their numerator copies, and the median selection, on every coin outcome. -/
theorem countCFG_steps_le [Fintype T] [Fintype N] [DecidableEq T] [DecidableEq N]
    (G : CNFGrammar T N) (n nr ns : ℕ) (c : Coins (ℕ × ℕ)) (hθ : 16 ≤ coreLimit G.size n nr) :
    Charged.steps rate (countCFG G n nr ns c) ≤
      (3 * G.rules.length + 2 + n * G.rules.length + n + n * n) * (384 * (n + G.size)) + 4 +
        ns * (coreLimit G.size n nr + 64 * n) + 64 * ns * (4 * n) := by
  have hS := steps_setup_le G n nr
  have ht := setup_theta' G n nr
  unfold countCFG
  simp only [Charged.steps_bind]
  generalize (setup G n nr).val = tb at ht ⊢
  have hr : Charged.steps rate (tableRead (tb.prod G.start n)) = 4 := by
    simp [tableRead, rate, opCost]
  rw [hr]
  have hrest : Charged.steps rate
      (if (!(tableRead (tb.prod G.start n)).val) = true then (pure 0 : Prog ℚ)
          else do
            let nums ←
              Charged.repeatFor
                  (fun i acc => do
                    let num ← core tb c i nr G.start
                    chargeN Op.copyWord (4 * n)
                    pure (acc ++ [num]))
                  ns []
            let med ← selectRank ((ns + 1) / 2 - 1) (4 * n) nums
            pure ((med : ℚ) / (nr : ℚ))) ≤
      ns * (coreLimit G.size n nr + 64 * n) + 64 * ns * (4 * n) := by
    split
    · simp
    · simp only [Charged.steps_bind, Charged.steps_pure, Nat.add_zero]
      have h3 : ∀ xs : List ℕ, Charged.steps rate (selectRank ((ns + 1) / 2 - 1) (4 * n) xs) =
          64 * xs.length * (4 * n) := by
        intro xs; simp [selectRank, rate, opCost, selectFactor]
      have hc : Charged.steps rate (chargeN Op.copyWord (4 * n)) = 64 * n := by
        simp [chargeN, rate, opCost]; ring
      have hlen : ∀ F : ℕ → List ℕ → Prog (List ℕ),
          (∀ i acc, ∃ x, (F i acc).val = acc ++ [x]) →
          (Charged.repeatFor F ns []).val.length = ns := by
        intro F hF
        unfold Charged.repeatFor
        rw [foldl_append_length]
        · simp
        · intro b a; exact hF a b
      rw [h3, hlen _ (fun i acc =>
        ⟨(core tb c i nr G.start).val, by simp only [Charged.val_bind, Charged.val_pure]⟩)]
      refine Nat.add_le_add (Charged.steps_repeatFor_le rate ?_ ns []) le_rfl
      intro r b
      simp only [Charged.steps_bind, Charged.steps_pure, Nat.add_zero, hc]
      have := core_steps_le tb c r nr G.start (ht ▸ hθ)
      rw [ht] at this
      omega
  omega

end Top

/-- INTERNAL: the arithmetic `O(n_sθ + g²n⁵ + n n_s) = O(n_sθ)` with the constant made explicit (`2^30 g² n⁵ n_r n_s`).
-/
theorem total_le (g n nr ns R : ℕ) (hR : R ≤ g) (hg : 1 ≤ g) (hn : 1 ≤ n) (hnr : 1 ≤ nr)
    (hns : 1 ≤ ns) :
    (3 * R + 2 + n * R + n + n * n) * (384 * (n + g)) + 4 +
        ns * (2 ^ 29 * g ^ 2 * n ^ 5 * nr + 64 * n) + 64 * ns * (4 * n) ≤
      2 ^ 30 * (g ^ 2 * n ^ 5 * nr * ns) := by
  have hnn : 1 ≤ n * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hng : n ≤ n * g := Nat.le_mul_of_pos_right n hg
  have hgn : g ≤ n * g := Nat.le_mul_of_pos_left g hn
  have hnng1 : g ≤ n * n * g := Nat.le_mul_of_pos_left g hnn
  have hnng2 : n * g ≤ n * n * g := by
    have := Nat.mul_le_mul_right g (Nat.le_mul_of_pos_left n hn : n ≤ n * n); simpa using this
  have hnng3 : n * n ≤ n * n * g := Nat.le_mul_of_pos_right _ hg
  have hnR : n * R ≤ n * g := Nat.mul_le_mul_left n hR
  have hX : 3 * R + 2 + n * R + n + n * n ≤ 8 * (n * n * g) := by
    have : 1 ≤ n * n * g := le_trans hg hnng1
    omega
  have hY : 384 * (n + g) ≤ 768 * (n * g) := by omega
  have hXY := Nat.mul_le_mul hX hY
  set M := g ^ 2 * n ^ 5 * nr * ns with hM
  have hrest : 1 ≤ n ^ 2 * nr * ns := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h1 : n * n * g * (n * g) ≤ M := by
    have : n * n * g * (n * g) = g ^ 2 * n ^ 3 * 1 := by ring
    rw [this, hM]
    have := Nat.mul_le_mul_left (g ^ 2 * n ^ 3) hrest
    calc g ^ 2 * n ^ 3 * 1 ≤ g ^ 2 * n ^ 3 * (n ^ 2 * nr * ns) := this
      _ = g ^ 2 * n ^ 5 * nr * ns := by ring
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h2 : n * ns ≤ M := by
    have hq : 1 ≤ g ^ 2 * n ^ 4 * nr := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have := Nat.mul_le_mul_left (n * ns) hq
    calc n * ns = n * ns * 1 := by ring
      _ ≤ n * ns * (g ^ 2 * n ^ 4 * nr) := this
      _ = M := by rw [hM]; ring
  have e1 : ns * (2 ^ 29 * g ^ 2 * n ^ 5 * nr + 64 * n) = 2 ^ 29 * M + 64 * (n * ns) := by
    rw [hM]; ring
  have e2 : 64 * ns * (4 * n) = 256 * (n * ns) := by ring
  rw [e1, e2]
  have e3 : 8 * (n * n * g) * (768 * (n * g)) = 6144 * (n * n * g * (n * g)) := by ring
  rw [e3] at hXY
  omega


/-- INTERNAL: `n_r = ⌈ε⁻²⌉ ≤ 2ε⁻²`, `n_s = ⌈log₂ δ⁻¹⌉ ≤ 2 ln δ⁻¹ / ln 2`, both at least 1, for `0 < ε ≤ 1`, `0 < δ ≤ 1/2`.
-/
theorem params_le (ε δ : ℝ) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hδ₀ : 0 < δ) (hδ₁ : δ ≤ 1 / 2) :
    1 ≤ CFG.Run.repetitions ε ∧
    ((CFG.Run.repetitions ε : ℕ) : ℝ) ≤ 2 * (ε ^ 2)⁻¹ ∧
    1 ≤ CFG.Run.cores δ ∧
    ((CFG.Run.cores δ : ℕ) : ℝ) ≤ 2 * Real.log δ⁻¹ / Real.log 2 := by
  have hx : 1 ≤ (ε ^ 2)⁻¹ := by
    have : ε ^ 2 ≤ 1 := pow_le_one₀ hε₀.le hε₁
    exact one_le_inv_iff₀.mpr ⟨by positivity, this⟩
  have hδinv : 2 ≤ δ⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hδ₀]; simpa using hδ₁
  have hL : Real.log 2 ≤ Real.log δ⁻¹ := Real.log_le_log (by norm_num) hδinv
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hb : 1 ≤ Real.logb 2 δ⁻¹ := by
    rw [Real.logb, le_div_iff₀ hl2]; linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold CFG.Run.repetitions
    exact Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (by linarith)))
  · unfold CFG.Run.repetitions
    have := Nat.ceil_lt_add_one (show 0 ≤ (ε ^ 2)⁻¹ by linarith)
    linarith
  · unfold CFG.Run.cores
    exact Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.ceil_pos.mpr (by linarith)))
  · unfold CFG.Run.cores
    have := Nat.ceil_lt_add_one (show 0 ≤ Real.logb 2 δ⁻¹ by linarith)
    have e : 2 * Real.log δ⁻¹ / Real.log 2 = 2 * Real.logb 2 δ⁻¹ := by
      rw [Real.logb]; ring
    rw [e]; linarith


end CFG.Analysis.RunningTime

/-- The running-time bound for `CFG.countCFG_time` uses the paper’s base-two logarithm.
The proof of the running-time half of `thm:main-new`
uses `c = 2^32`. -/
theorem CFG.Analysis.countCFG_time_proof (hprior : Prior) : ∃ c : ℝ, 0 < c ∧ ∀ {T N : Type} [Fintype T] [Fintype N] [DecidableEq T] [DecidableEq N] (G : CFG.CNFGrammar T N) (n : ℕ) (ε δ : ℝ), 2 ≤ n → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 / 2 → ∀ p ∈ (CFG.Run.cfgLaw G n ε δ).support, (Arlib.Computation.Charged.steps CFG.Model.Operations.rate p : ℝ) ≤ c * (G.size : ℝ) ^ 2 * (n : ℝ) ^ 5 * (ε ^ 2)⁻¹ * Real.logb 2 δ⁻¹ := by
  open CFG.Analysis.RunningTime in
  refine ⟨2 ^ 32, by positivity, ?_⟩
  intro T N _ _ _ _ G n ε δ hn hε₀ hε₁ hδ₀ hδ₁ p hp
  obtain ⟨hnr1, hnr, hns1, hns⟩ := params_le ε δ hε₀ hε₁ hδ₀ hδ₁
  unfold CFG.Run.cfgLaw at hp
  rw [PMF.support_map] at hp
  obtain ⟨coins, -, rfl⟩ := hp
  set nr := CFG.Run.repetitions ε with hnrdef
  set ns := CFG.Run.cores δ with hnsdef
  have hN1 : 1 ≤ Fintype.card N := Fintype.card_pos_iff.mpr ⟨G.start⟩
  have hg : 1 ≤ G.size := by unfold CFG.CNFGrammar.size; omega
  have hR : G.rules.length ≤ G.size := by unfold CFG.CNFGrammar.size; omega
  have hθ : 16 ≤ CFG.Program.coreLimit G.size n nr := by
    unfold CFG.Program.coreLimit
    have h1 : 1 ≤ G.size ^ 2 * n ^ 5 * nr := Nat.one_le_iff_ne_zero.mpr (by positivity)
    calc 16 ≤ 2 ^ 29 * 1 := by norm_num
      _ ≤ 2 ^ 29 * (G.size ^ 2 * n ^ 5 * nr) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ 29 * G.size ^ 2 * n ^ 5 * nr := by ring
  have hA := countCFG_steps_le G n nr ns coins hθ
  unfold CFG.Program.coreLimit at hA
  have hB := total_le G.size n nr ns G.rules.length hR hg (by omega) hnr1 hns1
  have hnat := le_trans hA hB
  have hreal : (Arlib.Computation.Charged.steps CFG.Model.Operations.rate
      (CFG.Program.countCFG G n nr ns coins) : ℝ) ≤
      2 ^ 30 * ((G.size : ℝ) ^ 2 * (n : ℝ) ^ 5 * (nr : ℝ) * (ns : ℝ)) := by
    exact_mod_cast hnat
  refine le_trans hreal ?_
  calc 2 ^ 30 * ((G.size : ℝ) ^ 2 * (n : ℝ) ^ 5 * (nr : ℝ) * (ns : ℝ))
      ≤ 2 ^ 30 * ((G.size : ℝ) ^ 2 * (n : ℝ) ^ 5 * (2 * (ε ^ 2)⁻¹) *
          (2 * Real.log δ⁻¹ / Real.log 2)) := by
        gcongr
    _ = 2 ^ 32 * (G.size : ℝ) ^ 2 * (n : ℝ) ^ 5 * (ε ^ 2)⁻¹ * Real.logb 2 δ⁻¹ := by
        rw [Real.logb]
        ring

/-! ### Run record
Newest first. History, not instruction — what this file claims is above.

* r1 · proved · `countCFG_time_proof` via `core_steps_le` (cost Hoare calculus), `steps_setup_le`, `countCFG_steps_le`, `total_le`, `params_le`; `c = 2^32 / ln 2`
-/
