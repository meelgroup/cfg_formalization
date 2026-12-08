import Arlib.Computation.Charged
import Arlib.Computation.Rand
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Sort

/-!
# Operations: the word-operation charges of the paper's randomized word RAM

The time claim of `thm:main-new` counts word
operations of a randomized word RAM.  The paper does
not argue at the instruction level: its appendix
splits the algorithm into **blocks** and gives each block a word-operation figure.
This file is that price list, and nothing else.  `Model/Program.lean` charges the
blocks as it performs them, so the cost of a run is the sum of the blocks it ran.

Arlib's standard currency `StdOp` prices container operations (rosters, queues, …),
which is not what the paper counts, so the currency here is project-local
(outcome 2 of the playbook): `Op` names the paper's blocks and `rate` gives each its
figure.  Randomness is arlib's sealed `Coins` family of fair bits; its one operation
`RandOp.flip` is filed under `Op.rand`.

## Conventions taken from the paper

* **Figures are exact charges.**  The appendix gives "at most" figures.  Because
  interruption at `θ` and the counter of `chooseScale` depend on the charges, the model
  must fix them; each figure is used as the exact charge (modeling convention, see
  the report).
* **Budget checks are separate operations.**  Every block of a bounded core is preceded
  by a 4-operation check-and-deduct.
  The appendix figures *include* that check (e.g. "rule/split test … and budget check
  cost at most 2·10+8+4 = 32").  So each block below is priced at its figure *minus 4*,
  and `Program.block` adds one `budgetCheck` (4); the sum is the paper's figure.
  Blocks the paper merges under one check (interval setup with the first head
  initialization) are charged under one check.
* **Multi-word quantities are charged per word**, using operations whose figure is per
  word: a root increment or initialisation is `n` × `rootWord` (= 512n,
  "Allow 512n operations per root increment … and 512n per repetition").
* **Shared setup** is charged per setup *task*: `n + g` × `setupWord` (= 384(n+g),
  "Each task costs at most 128+8(n+g)·32 ≤ 384(n+g)").
* **Final median.**  The paper copies the `O(n)`-word numerators and selects the
  median "by linear-time selection on pointers with O(n)-word comparisons"
  for a cost of
  `O(n·n_s)` operations, with no constant given.  `selectRank` is that named
  subroutine (Blum–Floyd–Pratt–Rivest–Tarjan linear-time selection): its value is the
  rank-`k` element (by definition, computed here by sorting) and its charge is
  `selectFactor` word operations per element per numerator word.  The constants
  `selectFactor` and `copyWord` are modeling choices (the paper gives only `O(·)`).

Not modelled (the claim does not require them; see the binding resource contract):
registers, addresses, the `W`-bit word size and overflow, an instruction-level RAM.
-/

set_option autoImplicit false

namespace CFG.Model

namespace Operations

open Arlib.Computation

/-- The paper's charged blocks.  The figure in brackets is the charge of the block
*including* its 4-operation budget check, as the appendix states it. -/
inductive Op where
  /-- Budget check and deduct before a block: compare, branch, subtract, store [4]. -/
  | budgetCheck
  /-- Normal end of a bounded core: the 16-operation reserve [16]. -/
  | coreExit
  /-- End after a failed check: the reserve less the failed check's 4 operations [12]. -/
  | abortExit
  /-- Control of one random-bit trial; with the draw and the check, [16]. -/
  | bitControl
  /-- A primitive operation on arlib's sealed randomness (only `flip` is used): drawing
  one fair bit is one word operation. -/
  | rand (o : RandOp)
  /-- Chart entry lookup: select chart, pointer lookup, address, load [10] (op 1). -/
  | chartLookup
  /-- Rule/split test besides its two lookups: loads, test, loop control [32] (op 2). -/
  | ruleSplitTest
  /-- Head initialization `T[A,i,j] ← 0` [8] (op 3). -/
  | headInit
  /-- Rule setup for the scan over cuts [16] (op 4). -/
  | ruleSetup
  /-- Interval setup; shares the first head initialization's check [16] (op 5). -/
  | intervalSetup
  /-- Copy one symbol into `w₁w₂` or initialise one directory entry [12] (op 6). -/
  | copyOrInit
  /-- Candidate setup: arrays, loop bounds, chart addresses [32] (op 7). -/
  | candidateSetup
  /-- Visiting one further split in the membership test, before its rule tests [8]
  ("visiting at most ℓ of them at 32r_A + 8 operations each, including setup"). -/
  | splitSetup
  /-- One pair visit: iteration, pointer and rate arithmetic, recording [128]. -/
  | pairVisit
  /-- Bucket insertion of a record in `chooseScale` [32]. -/
  | bucketInsert
  /-- Record traversal in the bucket scan of `chooseScale` [32]. -/
  | recordTraverse
  /-- Counter reads, update and stopping check in `chooseScale` [32]. -/
  | counterUpdate
  /-- Initialising or scanning one bucket header [16]. -/
  | bucketHeader
  /-- A state, rule or split loop setup/exit block, incl. scale-budget arithmetic [128]. -/
  | loopBlock
  /-- Stored chart: setup of one interval [16]. -/
  | chartCellCopy
  /-- Stored chart: lookup, copy and loop control of one head entry [32]. -/
  | chartEntryCopy
  /-- Stored chart: one row-directory entry or the outer loop [16]. -/
  | chartDirectory
  /-- Terminal chart: one head entry or one terminal-rule scan step [8]. -/
  | termChartEntry
  /-- One word of a root increment or of a per-repetition root initialisation [512]. -/
  | rootWord
  /-- One `(n+g)`-unit of a shared-setup task [384]. -/
  | setupWord
  /-- Reading `E(S,n)` and branching on it in `countCFG` (Line 2) [4]. -/
  | tableRead
  /-- Copying one word of a core-output numerator for the median [16]. -/
  | copyWord
  /-- Selection work per element per numerator word [1] (charged `selectFactor` times). -/
  | selectWord
  deriving DecidableEq, Repr, Fintype

/-- The storage kind.  No space bound is claimed; one kind suffices. -/
inductive Cell where
  | word
  deriving DecidableEq

/-- Word operations charged by one instance of each operation.  Together with the
4-operation `budgetCheck` preceding each block of a bounded core, these are the
appendix's figures. -/
def opCost : Op → ℕ
  | .budgetCheck => 4
  | .coreExit => 16
  | .abortExit => 12
  | .bitControl => 11
  | .rand _ => 1
  | .chartLookup => 10
  | .ruleSplitTest => 8
  | .headInit => 4
  | .ruleSetup => 12
  | .intervalSetup => 16
  | .copyOrInit => 8
  | .candidateSetup => 28
  | .splitSetup => 4
  | .pairVisit => 124
  | .bucketInsert => 28
  | .recordTraverse => 28
  | .counterUpdate => 28
  | .bucketHeader => 12
  | .loopBlock => 124
  | .chartCellCopy => 12
  | .chartEntryCopy => 28
  | .chartDirectory => 12
  | .termChartEntry => 4
  | .rootWord => 512
  | .setupWord => 384
  | .tableRead => 4
  | .copyWord => 16
  | .selectWord => 1

/-- **The rate the time claim is stated in**: word operations per charged operation. -/
def rate : Rate Op where
  cost := opCost
  one_le := by intro o; cases o <;> first | decide | exact Nat.le_refl 1

/-- The randomness operations are filed under `Op.rand`. -/
instance instRandOpsOp : RandOps Op where
  charge := Op.rand
  charge_injective := fun _ _ h => Op.rand.inj h

/-- Selection work per element per numerator word in `selectRank` (modeling constant:
the paper states only `O(n_s)` comparisons of `O(n)`-word numerators). -/
def selectFactor : ℕ := 64

/-! ## Charged primitives -/

/-- Perform one block of kind `o` (one charge of `o`). -/
def charge (o : Op) : Charged Op Cell Unit := Charged.op o ()

/-- Perform `k` instances of `o`, for a block whose price is per word or per unit
(a multi-word root increment, a setup task of `n + g` units). -/
def chargeN (o : Op) (k : ℕ) : Charged Op Cell Unit := Charged.opMany o k ()

/-- The 4-operation budget check.  `ok` is the comparison the check performs
(`spent + c + reserve ≤ θ`); the check returns it. -/
def budgetCheck (ok : Bool) : Charged Op Cell Bool := Charged.op .budgetCheck ok

/-- One random-bit trial's body: the bit-trial control and the draw of the fair bit
with index `idx` from the sealed family `coins` (`true` = the bit is `1`). -/
def drawBit (coins : Coins (ℕ × ℕ)) (idx : ℕ × ℕ) : Charged Op Cell Bool := do
  charge .bitControl
  Coins.flip idx coins

/-- Read a shared-table bit and branch on it. -/
def tableRead (b : Bool) : Charged Op Cell Bool := Charged.op .tableRead b

/-- One shared-setup task, of `units = n + g` units at 384 operations each. -/
def setupTask (units : ℕ) : Charged Op Cell Unit := chargeN .setupWord units

/-- **Linear-time selection** (the paper's "linear-time selection on pointers with
`O(n)`-word comparisons"): returns the element of rank `k` (0-based) of `xs` in
nondecreasing order, i.e. `(mergeSort xs)[k]`, charging `selectFactor` word operations
per element per numerator word (`words` words per numerator). -/
def selectRank (k words : ℕ) (xs : List ℕ) : Charged Op Cell ℕ :=
  Charged.opMany .selectWord (selectFactor * xs.length * words)
    ((xs.mergeSort (fun a b => decide (a ≤ b))).getD k 0)

end Operations

end CFG.Model
