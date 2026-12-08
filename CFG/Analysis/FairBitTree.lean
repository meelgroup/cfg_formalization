import CFG.Analysis.Accuracy

/-!
# Finite computations on fresh fair bits

A tree branches on the next bit. Its depth bounds how much of any tape can be
observed, even when earlier bits determine how the computation continues.
-/

namespace CFG.Analysis

/-- A finite decision tree whose nodes each read a fresh bit. -/
inductive FairBitTree (α : Type) where
  | leaf (x : α)
  | read (zero one : FairBitTree α)

namespace FairBitTree

variable {α β : Type}

/-- Continue from the value at each leaf. -/
def bind : FairBitTree α → (α → FairBitTree β) → FairBitTree β
  | .leaf x, f => f x
  | .read zero one, f => .read (zero.bind f) (one.bind f)

instance : Monad FairBitTree where
  pure := leaf
  bind := bind

/-- Every branch reads an independent fair bit. -/
noncomputable def law : FairBitTree α → PMF α
  | .leaf x => PMF.pure x
  | .read zero one => Run.fairBit.bind fun b => if b then one.law else zero.law

/-- A fixed tape determines the leaf visited. -/
def eval : FairBitTree α → (ℕ → Bool) → α
  | .leaf x, _ => x
  | .read zero one, bits =>
    if bits 0 then one.eval (fun i => bits (i+1)) else zero.eval (fun i => bits (i+1))

/-- Maximum number of bits read on any branch. -/
def depth : FairBitTree α → ℕ
  | .leaf _ => 0
  | .read zero one => max zero.depth one.depth + 1

/-- A finite list of bits gives a tape padded with zeroes. -/
def bitAt (bits : List Bool) (i : ℕ) : Bool := bits[i]?.getD false

@[simp] theorem law_pure (x : α) : (pure x : FairBitTree α).law = PMF.pure x := rfl

@[simp] theorem law_read (zero one : FairBitTree α) :
    (read zero one).law = Run.fairBit.bind fun b => if b then one.law else zero.law := rfl

@[simp] theorem law_bind (t : FairBitTree α) (f : α → FairBitTree β) :
    (t >>= f).law = t.law.bind (fun x => (f x).law) := by
  induction t with
  | leaf x => exact (PMF.pure_bind x (fun x => (f x).law)).symm
  | read zero one ihZero ihOne =>
    change Run.fairBit.bind (fun b => if b then (one >>= f).law else (zero >>= f).law) = _
    rw [law_read, PMF.bind_bind]
    congr 1
    funext b
    cases b <;> simp [ihZero, ihOne]

/-- Every leaf reached by fixing bits belongs to the sampling law's support. -/
theorem eval_mem_support (t : FairBitTree α) (bits : ℕ → Bool) :
    t.eval bits ∈ t.law.support := by
  induction t generalizing bits with
  | leaf x => exact (PMF.mem_support_pure_iff x x).mpr rfl
  | read zero one ihZero ihOne =>
    apply (PMF.mem_support_bind_iff _ _ _).mpr
    refine ⟨bits 0, ?_, ?_⟩
    · simp [Run.fairBit]
    · cases h : bits 0 <;> simp only [eval, h, ite_true, Bool.false_eq_true, ite_false]
      · exact ihZero _
      · exact ihOne _

/-- Only finitely many values of a fair-bit computation can be reached. -/
theorem support_finite (t : FairBitTree α) : t.law.support.Finite := by
  induction t with
  | leaf x => simp [law, PMF.support_pure]
  | read zero one ihZero ihOne =>
    refine (ihZero.union ihOne).subset ?_
    intro x hx
    obtain ⟨b, _, hb⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
    cases b
    · exact Or.inl hb
    · exact Or.inr hb

/-- An independent finite fair-bit window recovers the exact law of the tree
once its length is at least the depth. -/
theorem eval_iidList (t : FairBitTree α) (m : ℕ) (hm : t.depth ≤ m) :
    (iidList Run.fairBit m).map (fun bits => t.eval (bitAt bits)) = t.law := by
  induction t generalizing m with
  | leaf x => exact PMF.map_const _ _
  | read zero one ihZero ihOne =>
    cases m with
    | zero => simp [depth] at hm
    | succ m =>
      have hz : zero.depth ≤ m := by simp only [depth] at hm; omega
      have ho : one.depth ≤ m := by simp only [depth] at hm; omega
      rw [iidList, PMF.map_bind, law_read]
      congr 1
      funext b
      rw [PMF.map_comp]
      cases b
      · exact ihZero m hz
      · exact ihOne m ho

end FairBitTree
end CFG.Analysis
