import CFG.Model.Program

/-!
# Interface/Encoding

Sections 1–3 give definitional views of the program and its charged computations.
Section 4 represents the paper's closed intervals by the offsets and lengths used
in the program's state loops and membership charts.

## 1. Class indirection

The program is written in the project-local currency `Model.Operations.Op` (it does not
use arlib's `StdOp`; see `Model/Operations.lean`).  The **only** arlib operation class
the program goes through is `RandOps`, via `Coins.flip`, which charges
`randOpcode Op .flip`; the statements and the price list name `Op.rand .flip`.  The two
are definitionally equal and not syntactically equal, so `randOpcode_eq` collapses the
class, once for every `RandOp`.  The storage kind `Cell` has a single constructor and no
class goes through it, so there is nothing to collapse there.  `rate_cost` exposes the
rate's charges as `opCost`, so `Charged.steps rate` unfolds to the price list.

## 2. Views of a run (specification-only)

* `bit c i k` — whether bit `k` of core `i` came up `1` in the sealed fair-bit family
  `c` (the program reads it only through the charged `Operations.drawBit`).
* `tables G n nr` — the value of the shared setup (`Program.setup`), i.e. the read-only
  tables `g`, `E = productive(G,n)`, `κ_ℓ`, … of Lines 1, 3, 4 of `alg:counter-new`.
* `coreNum tb c i nr S` — the value of bounded core `i` (`Program.core`): the numerator
  `Σ_r Y_r(q_*)` over the denominator `n_r`, or `0` if interrupted (Line 5).
* `estOn G n nr ns c` — the estimate `est` that one run of `Program.countCFG` returns
  on the bit family `c`.

The fold lemmas (`val_setup`, `val_core`, `val_countCFG`) are `@[simp]`
in the folding direction, so `simp` normalises a value read of a `Model/` computation to
the named view.

## 3. Handles on `Model/` subterms

* `val_drawBit` — a bit trial's body returns `bit` of the family.
* `val_tableRead`, `val_budgetCheck` — the Line-2 table read and the budget check
  return the Boolean they were given.
* `val_selectRank` — the median subroutine returns the rank-`k` element of the sorted
  list (`(n_s+1)/2 − 1` is passed by `countCFG`, i.e. the `⌈n_s/2⌉`-th smallest).

Correspondence with the restatement's `algorithmTranscript`: `tables` is countCFG
L1/L3/L4 (`productive`, `θ`, `κ_ℓ`); `val_tableRead` is L2 (`ln:counter-empty`);
`coreNum` is L5 (`ln:counter-cores`, one `countCFGcore`); `val_selectRank` is L6
(`ln:counter-median`); `val_drawBit` is the fair-bit primitive behind every zero-bit
realisation; `estOn` is the returned `est` on a fixed bit family.

**Not here: the law of `est`.**  This module imports only the built `Model/` modules
(`Prelude`, `Operations`, `Program`); `Model/Run.lean`, which defines `Run.cfgLaw`, has
no build artifact at this boundary, so the pushforward `(Run.cfgLaw G n ε δ).map
Charged.val` and the unfolding of `Run.cfgLaw` are left to a module that can import it.

Facts that are *not* `rfl` — that `(Program.countCFG …).val` is `0` when `E(S,n) = 0`
and otherwise the selected numerator over `n_r`, the value of a `foldlWhile` step,
`(tables G n nr).theta = coreLimit …`, —
are claims and belong in `Interface/ProgramModel.lean` with proofs.
-/

set_option autoImplicit false

namespace CFG.Interface

open Arlib.Computation (Charged Coins RandOp RandOps randOpcode)
open CFG.Model.Operations

/-! ## 1. Class indirection -/

/-- **`RandOps` collapse.**  The randomness opcode of the project currency is
`Op.rand`: arlib's `randOpcode Op o` (what `Coins.flip` charges) is `Op.rand o`. -/
@[simp] theorem randOpcode_eq (o : RandOp) : randOpcode Op o = Op.rand o := rfl

/-- The rate the time claim is stated in charges each operation its `opCost`. -/
@[simp] theorem rate_cost (o : Op) : rate.cost o = opCost o := rfl

/-! ## 2. Views of a run -/

section Views

variable {T N : Type}

/-- Whether bit `k` of core `i` is `1` in the sealed fair-bit family `c`.
**Specification-only** (reads `Coins.heads'`). -/
noncomputable def bit (c : Coins (ℕ × ℕ)) (i k : ℕ) : Bool :=
  decide ((i, k) ∈ c.heads')

/-- The shared read-only tables computed by the setup of `countCFG`. -/
noncomputable def tables [Fintype T] [Fintype N] [DecidableEq N]
    (G : CNFGrammar T N) (n nr : ℕ) : Program.Tables T N :=
  (Program.setup G n nr).val

/-- The output numerator of bounded core `i` (over the common denominator `n_r`). -/
noncomputable def coreNum [DecidableEq T] [DecidableEq N] (tb : Program.Tables T N)
    (c : Coins (ℕ × ℕ)) (i nr : ℕ) (S : N) : ℕ :=
  (Program.core tb c i nr S).val

/-- The estimate `est` returned by one run of `countCFG` on the bit family `c`. -/
noncomputable def estOn [Fintype T] [Fintype N] [DecidableEq T] [DecidableEq N]
    (G : CNFGrammar T N) (n nr ns : ℕ) (c : Coins (ℕ × ℕ)) : ℚ :=
  (Program.countCFG G n nr ns c).val

@[simp] theorem val_setup [Fintype T] [Fintype N] [DecidableEq N]
    (G : CNFGrammar T N) (n nr : ℕ) :
    (Program.setup G n nr).val = tables G n nr := rfl

@[simp] theorem val_core [DecidableEq T] [DecidableEq N] (tb : Program.Tables T N)
    (c : Coins (ℕ × ℕ)) (i nr : ℕ) (S : N) :
    (Program.core tb c i nr S).val = coreNum tb c i nr S := rfl

@[simp] theorem val_countCFG [Fintype T] [Fintype N] [DecidableEq T] [DecidableEq N]
    (G : CNFGrammar T N) (n nr ns : ℕ) (c : Coins (ℕ × ℕ)) :
    (Program.countCFG G n nr ns c).val = estOn G n nr ns c := rfl

end Views

/-! ## 3. Handles on `Model/` subterms -/

section Handles

variable {T N : Type}

/-- A random-bit trial's body returns the bit of the family at that position. -/
@[simp] theorem val_drawBit (c : Coins (ℕ × ℕ)) (i k : ℕ) :
    (drawBit c (i, k)).val = bit c i k := rfl

/-- The Line-2 read of `E(S, n)` returns the table bit. -/
@[simp] theorem val_tableRead (b : Bool) : (tableRead b).val = b := rfl

/-- The budget check returns the comparison it performs. -/
@[simp] theorem val_budgetCheck (ok : Bool) : (budgetCheck ok).val = ok := rfl

/-- The selection subroutine returns the rank-`k` (0-based) element of `xs` in
nondecreasing order. -/
@[simp] theorem val_selectRank (k words : ℕ) (xs : List ℕ) :
    (selectRank k words xs).val = (xs.mergeSort (fun a b => decide (a ≤ b))).getD k 0 := rfl

end Handles

/-! ## 4. Interval states

The paper indexes positions from one and includes both endpoints of `[α,β]`.
The program stores each state using its nonterminal, zero-based offset, and length.
-/

/-- A nonempty interval of positions in a string of length `n`. -/
@[ext] structure PaperInterval (n : ℕ) where
  first : ℕ
  last : ℕ
  first_pos : 1 ≤ first
  ordered : first ≤ last
  last_le : last ≤ n

namespace PaperInterval

variable {n : ℕ} {T N : Type}

/-- The number of positions before the first position. -/
def offset (I : PaperInterval n) : ℕ := I.first - 1

/-- The number of positions from the first through the last. -/
def length (I : PaperInterval n) : ℕ := I.last - I.first + 1

/-- The core's valid pairs of offsets and lengths correspond bijectively to paper intervals. -/
def coordinates : PaperInterval n ≃ {p : ℕ × ℕ // 0 < p.2 ∧ p.1 + p.2 ≤ n} where
  toFun I := ⟨(I.offset, I.length), by
    rcases I with ⟨α, β, hα, hαβ, hβ⟩
    dsimp [offset, length]
    omega⟩
  invFun p := ⟨p.val.1 + 1, p.val.1 + p.val.2, by omega, by omega, p.property.2⟩
  left_inv I := by
    rcases I with ⟨α, β, hα, hαβ, hβ⟩
    apply PaperInterval.ext <;> dsimp [offset, length] <;> omega
  right_inv p := by
    rcases p with ⟨⟨a, ℓ⟩, hℓ, hfit⟩
    apply Subtype.ext
    apply Prod.ext <;> dsimp [offset, length]
    omega

/-- The lengths and starts enumerated by `Program.repetition` and `Pseudocode.repetition`
are exactly the pairs represented by `coordinates`. -/
theorem mem_repetition_indices (a ℓ n : ℕ) :
    (ℓ ∈ List.range' 1 n ∧ a ∈ List.range (n + 1 - ℓ)) ↔
      0 < ℓ ∧ a + ℓ ≤ n := by
  rw [List.mem_range'_1, List.mem_range]
  omega

/-- Containment in closed coordinates is containment in the program's offsets. -/
theorem contains_iff (I J : PaperInterval n) :
    (I.first ≤ J.first ∧ J.last ≤ I.last) ↔
      I.offset ≤ J.offset ∧ J.offset + J.length ≤ I.offset + I.length := by
  rcases I with ⟨α, β, hα, hαβ, hβ⟩
  rcases J with ⟨γ, δ, hγ, hγδ, hδ⟩
  dsimp [offset, length]
  omega

/-- Disjoint closed intervals correspond to disjoint half-open spans in the program. -/
theorem disjoint_iff (I J : PaperInterval n) :
    (I.last < J.first ∨ J.last < I.first) ↔
      I.offset + I.length ≤ J.offset ∨ J.offset + J.length ≤ I.offset := by
  rcases I with ⟨α, β, hα, hαβ, hβ⟩
  rcases J with ⟨γ, δ, hγ, hγδ, hδ⟩
  dsimp [offset, length]
  omega

/-- The full interval `[1,n]` of a nonempty string. -/
def root (n : ℕ) (hn : 1 ≤ n) : PaperInterval n := ⟨1, n, by decide, hn, le_rfl⟩

/-- The root uses offset zero and the full string length. -/
theorem root_coordinates (hn : 1 ≤ n) :
    (root n hn).offset = 0 ∧ (root n hn).length = n := by
  dsimp [root, offset, length]
  omega

/-- The left child of a split after the first `k` letters occupies `[α,α+k−1]`. -/
def leftChild (I : PaperInterval n) (k : ℕ) (hk : 1 ≤ k) (hlt : k < I.length) :
    PaperInterval n :=
  ⟨I.first, I.first + k - 1, I.first_pos, by omega, by
    unfold length at hlt
    have := I.ordered
    have := I.last_le
    omega⟩

/-- The right child after the same split occupies `[α+k,β]`. -/
def rightChild (I : PaperInterval n) (k : ℕ) (hlt : k < I.length) : PaperInterval n :=
  ⟨I.first + k, I.last, by have := I.first_pos; omega, by
    unfold length at hlt
    have := I.ordered
    omega, I.last_le⟩

/-- The two closed child intervals address the sample tables at the offsets and lengths
used by `Pseudocode.occurrences`. -/
theorem split_coordinates (I : PaperInterval n) {k : ℕ} (hk : 1 ≤ k) (hlt : k < I.length) :
    (I.leftChild k hk hlt).offset = I.offset ∧ (I.leftChild k hk hlt).length = k ∧
      (I.rightChild k hlt).offset = I.offset + k ∧
      (I.rightChild k hlt).length = I.length - k := by
  rcases I with ⟨α, β, hα, hαβ, hβ⟩
  change k < β - α + 1 at hlt
  dsimp [leftChild, rightChild, offset, length]
  omega

/-- Local chart cell `(i,j)` occupies the absolute interval `[α+i−1,α+j−1]`. -/
def chartCell (I : PaperInterval n) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j)
    (hj : j ≤ I.length) : PaperInterval n :=
  ⟨I.first + i - 1, I.first + j - 1, by have := I.first_pos; omega, by omega, by
    have := I.ordered
    have := I.last_le
    unfold length at hj
    omega⟩

/-- The membership lookup reads a child chart when the absolute cell is inside that
child. A cell crossing the split reads the occurrence's temporary chart. -/
theorem look_chartCell (I : PaperInterval n) (r₁ r₂ : Program.Rec T N)
    (temp : Program.Chart N) (A : N) {k i j : ℕ} (hk : 1 ≤ k) (hlt : k < I.length)
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ I.length) :
    Program.look r₁ r₂ k temp A i j =
      let cell := I.chartCell i j hi hij hj
      if cell.last ≤ (I.leftChild k hk hlt).last then r₁.chart A i j
      else if (I.rightChild k hlt).first ≤ cell.first then r₂.chart A (i - k) (j - k)
      else temp A i j := by
  have hα := I.first_pos
  have left : I.first + j - 1 ≤ I.first + k - 1 ↔ j ≤ k := by omega
  have right : I.first + k ≤ I.first + i - 1 ↔ k < i := by omega
  simp only [Program.look, chartCell, leftChild, rightChild, left, right]

end PaperInterval
end CFG.Interface
