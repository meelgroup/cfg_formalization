import CFG.Model.Prelude
import CFG.Model.Operations
import CFG.Meta.CostSeal
import CFG.Meta.ModelClosure
import Mathlib.Data.List.Dedup
import Mathlib.Data.Nat.Log

/-!
# Program: `countCFG`, transcribed

The paper's algorithm `countCFG(G, n, ε, δ)` (Algorithm `alg:counter-new`)
uses `productive`, `countCFGcore` (Algorithm `alg:core-new`),
`chooseScale` (Algorithm `alg:choose-scale`), and `sample`
(Algorithm `alg:sample-new`). The appendix describes its membership charts,
tests, and bit-level draws in `sec:canonicalfilter-appendix`
and `sec:operation-appendix`.
This module implements them as one charged program in the currency
of `Model/Operations.lean`.

The run's cost is the sum of the blocks it charged (`Charged` has no other way to
spend); the run's value is the estimate.  Randomness is a separate argument: a sealed
family `coins : Coins (ℕ × ℕ)` of fair bits, where core `i` reads its bits
`(i, 0), (i, 1), …` in order through `bitTrial`, so no bit is ever read twice and
distinct cores, repetitions and states read distinct bits.  Its law is `Model/Run.lean`.

## Encoding decisions

* **Interval states** `q = (A, [α+1, α+ℓ])` use the head `A`, zero-based start `α`, and length `ℓ`. **Samples** `S_r(q)` are
  lists of `Rec` (word, rate exponent `e` with `p_r(w,q) = 2^{-e}`, membership chart),
  in insertion order; a repetition's samples are the map `Samples`.
* **Charts** `T[A,i,j]` (1-based positions inside the stored word) are functions.  The
  working chart of an occurrence reads entries inside a child interval from that
  child's stored chart and crossing entries (`i ≤ k < j`) from a temporary chart that
  the test fills by the recurrence `eq:chart-recurrence-new` (`look`, `fillCell`).
  Chart rows exist for rule heads only (a non-head derives nothing); the paper's
  `8|V|` head-initialisation charge per interval becomes `8·|heads|`, which only
  lowers charges.
* **Rates are exponents.**  With `L = ⌊log₂(κ_ℓ/d_e(q))⌋` (tabulated in setup) and
  child exponents `e₁, e₂`, the first stage at which an occurrence's retention
  probability is `1` is `j' = jmax − L − e₁ − e₂` (truncated at `0`; appendix,
  "Rate exponents and random bits"), and the rate of `sample(q, t_j, r)` is
  `a = min{round(t_j/d), 2^{-(e₁+e₂)}} = 2^{-max(jmax−j−L, e₁+e₂)}`.
* **Bounded core.**  Every block of a core is preceded by `guard`: a 4-operation
  `budgetCheck` that refuses the block when `spent + 4 + c + 16 > θ` (16 = reserve).
  `spent` is the core's own running total of charged operations, which the paper's
  algorithm keeps.  After a refusal
  nothing more is charged except `abortExit` (12, so the failed check and the exit
  together use the 16-operation reserve), and the core returns `0`.  A normal end
  charges `coreExit` (16).  Hence a core's total is `spent + 16 ≤ θ` on every path,
  and an uninterrupted run whose total (with checks and reserve) is `≤ θ` passes
  every check (both are proof obligations).  Each random-bit trial is its own block.
* **`C_e(w)`** is not a separate cost function: it is the difference of the core's
  `spent` counter across candidate construction and the membership test
  (`chooseScale`, "The difference in accumulated block charges … gives C_e(w)").  The
  counter `C` of `chooseScale` therefore uses exactly the charges of the cost claim.
* **Enumeration orders** (paper: any order fixed independently of the draws):
  lengths increasing, then `α` increasing, then rule heads in first-occurrence order;
  `Dec(q)` in rule order then split order; child-sample pairs in insertion order;
  bucket records scanned in reverse insertion order (head insertion).
* **Selection.**  The final median is `Operations.selectRank` at rank
  `⌈n_s/2⌉ − 1 = (n_s+1)/2 − 1` (0-based) of the numerators; the outputs share the
  denominator `n_r`, so the median of the estimates is that numerator over `n_r`.

## Correspondence ledger

| paper | Lean |
|---|---|
| `alg:counter-new` L1 (`ln:counter-productivity`): `g`, `E ← productive(G,n)` | `setup` (`Tables.g`, `Tables.prod`) |
| L2 (`ln:counter-empty`): `if E(S,n)=0 return 0` | `countCFG` (`tableRead`, early `return 0`) |
| L3 (`ln:counter-parameters`): `n_r, n_s, θ = 2^29 g² n⁵ n_r` | `n_r, n_s` are the arguments `nr ns` (computed from `ε, δ` in `Model/Run.lean`, uncharged: "supply the integers"); `θ = coreLimit g n nr` in `setup` |
| L4 (`ln:counter-scales`): `κ_ℓ = ⌈32n√(n/ℓ)⌉` | `leastKappa` (least `z` with `ℓz² ≥ 2^10 n³`), tabulated in `setup` |
| L5 (`ln:counter-cores`): `n_s` bounded cores | `countCFG` (`Charged.repeatFor … ns`), `core` |
| L6 (`ln:counter-median`): median | `selectRank ((ns+1)/2 - 1)`, then `/ nr` |
| `productive(G,n)` | `setup`, one task per (length, rule) |
| core loop (`ln:core-order`): `n_r` repetitions, productive states bottom-up | `core`, `repetition` |
| core scale (`ln:core-scale`): `t = κ₁/|L(q)|` or `chooseScale(q,r)` | `Tables.termExp` (exponent of `round(κ₁/N(q))`), `chooseScale` |
| core sample (`ln:core-stored`): `sample(q,t,r)` | `terminalSample`, `sampleInternal` |
| root sum (`ln:core-count`): `Y_r(q_*) = Σ 1/p_r(w,q_*)` | `repetition` (root count, `2^e` per stored word) |
| core output (`ln:core-output`): `(1/n_r)Σ_r Y_r` | `core` returns the numerator; `countCFG` divides by `nr` |
| core operation limit `θ`, reserve 16, check before each block | `guard`, `block`, `bitTrial`, `core` (`abortExit`/`coreExit`) |
| `chooseScale` L1-L2 (`ln:choose-grid`) | `chooseScale` (`jmax`, `cbar`, `limit`, bucket headers) |
| `chooseScale` L3-L6 (`ln:choose-pairs`, `ln:choose-first-stage`) | `chooseScale`: `zeroRun` from `j'`, head insertion |
| `chooseScale` L7-L14 (`ln:choose-scan` … `ln:choose-last`) | `chooseScale`: scan, counter `C`, early return of the last completed index |
| `sample` terminal branch (`ln:sample-terminal` …) | `terminalSample`, `terminalChart` |
| `sample` internal branch (`ln:sample-rate`, `ln:sample-retain`, `ln:sample-filter`) | `sampleInternal`, `memTest`, `storeChart` |
| membership chart and test (appendix §Membership Charts and Tests) | `look`, `fillCell`, `fillCols`, `fillRows`, `testRules`, `memTest` |
| zero-bit realisations of `J` and of retention (appendix) | `zeroRun`, `bitTrial` |

Scales are carried as grid **indices** `j` (`t_j = κ_ℓ 2^{j−jmax}`); `chooseScale`
returns the index.  The uninterrupted core `C*` of the analysis is not part of the
program (it is a proof device, to be defined under `Analysis/`).

## Subroutines and their open obligations

Every subroutine below is implemented here; none is a parameter.  Correctness and
cost facts about them are proof obligations for `Analysis/` (none is assumed):
* `setup`: `prod A ℓ = true ↔ L_ℓ(A) ≠ ∅` for `1 ≤ ℓ ≤ n`; `kappa ℓ = ⌈32n√(n/ℓ)⌉`;
  `logk ℓ d = ⌊log₂(κ_ℓ/d)⌋`; `termExp A = −log₂ round(κ₁/N(A,·))`;
  total charge `O(g²n⁵)` (paper: `≤ 1536 g²n⁵`).
* `zeroRun` from `j'`: `Pr[J ≤ j] = 2^{-(j'−j)}` given the history; retention test
  succeeds with probability `2^{-m}`; fresh bits per draw.
* `memTest`: its Boolean decides `w₁w₂ ∉ ⋃_{e'≺e} L_{e'}(q)` against the full
  languages (needs chart correctness), and its charge `C_e(w)` satisfies
  `lem:canonical-filter-new` (i); `storeChart` satisfies (ii).
* `core`: total charge `≤ θ` on every path; output `0` when interrupted; agrees with the
  uninterrupted core whenever that core's total (with checks and reserve) is `≤ θ`.
* `selectRank`: value is the rank-`k` element (by definition); charge
  `selectFactor · n_s · 4n`.
-/

set_option autoImplicit false

namespace CFG.Program

open Arlib.Computation (Charged Coins RandOp)
open CFG.Model.Operations

/-- A charged computation in the paper's currency. -/
abbrev Prog (α : Type) : Type := Charged Op Cell α

/-- The per-core operation limit `θ = 2^29 g² n⁵ n_r` (Line 3 of `countCFG`). -/
def coreLimit (g n nr : ℕ) : ℕ := 2 ^ 29 * g ^ 2 * n ^ 5 * nr

/-- `κ_ℓ`, computed as the least natural `z` with `ℓ z² ≥ 2^10 n³`
("Binary search finds `κ_ℓ` as the least
integer `z ∈ [33n²]` satisfying `ℓz² ≥ 2^10 n³`").  With `x = ⌈2^10 n³ / ℓ⌉`,
`ℓz² ≥ 2^10 n³ ↔ z² ≥ x`, and the least such `z` is `⌊√(x−1)⌋ + 1` (or `0` if `x = 0`). -/
def leastKappa (n ℓ : ℕ) : ℕ :=
  let x := (2 ^ 10 * n ^ 3 + ℓ - 1) / ℓ
  if x = 0 then 0 else Nat.sqrt (x - 1) + 1

/-- The reserve of a bounded core. -/
def reserve : ℕ := 16

section

variable {T N : Type}

/-! ### Rule lists and shared tables -/

/-- A binary rule `head → left right`, with its position `idx` in the rule order. -/
structure BinRule (N : Type) where
  /-- Position of the rule in `G.rules` (the order `≺` breaks ties by). -/
  idx : ℕ
  /-- `A` of `A → BC`. -/
  head : N
  /-- `B` of `A → BC`. -/
  left : N
  /-- `C` of `A → BC`. -/
  right : N

/-- The binary rules `R₂`, in rule order. -/
def binRules (rules : List (CNFRule T N)) : List (BinRule N) :=
  rules.zipIdx.filterMap fun p =>
    match p.1 with
    | .binary A B C => some ⟨p.2, A, B, C⟩
    | .leaf _ _ => none

/-- The terminal rules `A → a`, in rule order. -/
def leafRules (rules : List (CNFRule T N)) : List (N × T) :=
  rules.filterMap fun r =>
    match r with
    | .binary _ _ _ => none
    | .leaf A a => some (A, a)

/-- The shared read-only tables of `countCFG` (Lines 1, 3, 4 and the appendix's
tabulated offsets), computed once and shared by all cores. -/
structure Tables (T N : Type) where
  /-- `g = |V| + |Σ| + |R|`. -/
  g : ℕ
  /-- The word length `n`. -/
  n : ℕ
  /-- The per-core limit `θ`. -/
  theta : ℕ
  /-- `⌈log₂ |Σ|⌉`, so `jmax(ℓ) = ℓ · jstep`. -/
  jstep : ℕ
  /-- The distinct rule heads, in first-occurrence order. -/
  heads : List N
  /-- All terminal rules. -/
  leaves : List (N × T)
  /-- All binary rules. -/
  bins : List (BinRule N)
  /-- Binary rules with a given head, in rule order. -/
  binsOf : N → List (BinRule N)
  /-- Terminals `a` with `A → a ∈ R`, in rule order (this is `L(q)` at a terminal `q`). -/
  leavesOf : N → List T
  /-- `r_A`, the number of binary rules with head `A`. -/
  rA : N → ℕ
  /-- The productivity table `E(A, ℓ)`. -/
  prod : N → ℕ → Bool
  /-- `κ_ℓ`. -/
  kappa : ℕ → ℕ
  /-- `⌊log₂(κ_ℓ / d)⌋` for `1 ≤ d ≤ ℓ/2`. -/
  logk : ℕ → ℕ → ℕ
  /-- The exponent of `round(κ₁ / N(q))` at a terminal state with head `A`:
  the number of doublings of `κ₁` needed to reach `N(q)`. -/
  termExp : N → ℕ

/-- Shared setup: Lines 1, 3 and 4 of `countCFG`, `productive(G,n)`, rule lists, and
the appendix's offset tables.  Each table entry is one setup task charged
`384 (n + g)`. -/
def setup [Fintype T] [Fintype N] [DecidableEq N] (G : CNFGrammar T N) (n nr : ℕ) :
    Prog (Tables T N) := do
  let g := G.size
  let u := n + g
  let bins := binRules G.rules
  let leaves := leafRules G.rules
  let heads := (G.rules.map CNFRule.head).dedup
  -- rule lists (binary rules, terminal rules, distinct heads): one task per rule
  Charged.foldl (fun (_ : Unit) (_ : CNFRule T N) => setupTask u) G.rules ()
  -- parameters `θ` and `⌈log₂|Σ|⌉`
  setupTask u
  setupTask u
  let t0 : Tables T N :=
    { g := g, n := n, theta := coreLimit g n nr, jstep := Nat.clog 2 (Fintype.card T),
      heads := heads, leaves := leaves, bins := bins, binsOf := fun _ => [],
      leavesOf := fun _ => [], rA := fun _ => 0, prod := fun _ _ => false,
      kappa := fun _ => 0, logk := fun _ _ => 0, termExp := fun _ => 0 }
  -- rule lists by head
  let t1 ← Charged.foldl (fun (t : Tables T N) (A : N) => do
      setupTask u
      let bA := bins.filter fun ρ => decide (ρ.head = A)
      let lA := (leaves.filter fun p => decide (p.1 = A)).map Prod.snd
      pure { t with
        binsOf := fun B => if B = A then bA else t.binsOf B
        leavesOf := fun B => if B = A then lA else t.leavesOf B
        rA := fun B => if B = A then bA.length else t.rA B }) heads t0
  -- `productive(G,n)`: lengths increasing; terminal rules at length 1, binary rules
  -- with productive children at every split
  let t2 ← Charged.foldl (fun (t : Tables T N) (ℓ : ℕ) =>
      Charged.foldl (fun (t : Tables T N) (r : CNFRule T N) => do
          setupTask u
          let gen : Bool :=
            match r with
            | .leaf _ _ => decide (ℓ = 1)
            | .binary _ B C =>
                (List.range' 1 (ℓ - 1)).any fun k => t.prod B k && t.prod C (ℓ - k)
          let A := r.head
          pure { t with
            prod := fun B m => if B = A ∧ m = ℓ then (t.prod B m || gen) else t.prod B m })
        G.rules t)
    (List.range' 1 n) t1
  -- `κ_ℓ` for `ℓ ∈ [n]`
  let t3 ← Charged.foldl (fun (t : Tables T N) (ℓ : ℕ) => do
      setupTask u
      pure { t with kappa := fun m => if m = ℓ then leastKappa n ℓ else t.kappa m })
    (List.range' 1 n) t2
  -- grid offsets `⌊log₂(κ_ℓ/d)⌋`, `2 ≤ ℓ ≤ n`, `1 ≤ d ≤ ℓ/2`
  let t4 ← Charged.foldl (fun (t : Tables T N) (ℓ : ℕ) =>
      Charged.foldl (fun (t : Tables T N) (d : ℕ) => do
          setupTask u
          let v := Nat.log 2 (t.kappa ℓ / d)
          pure { t with logk := fun m e => if m = ℓ ∧ e = d then v else t.logk m e })
        (List.range' 1 (ℓ / 2)) t)
    (List.range' 2 (n - 1)) t3
  -- terminal exponents, by rule head
  Charged.foldl (fun (t : Tables T N) (A : N) => do
      setupTask u
      let v := Nat.clog 2 (((t.leavesOf A).length + t.kappa 1 - 1) / t.kappa 1)
      pure { t with termExp := fun B => if B = A then v else t.termExp B }) heads t4

/-! ### The bounded core's budget -/

/-- The state every block of a bounded core threads: operations spent so far
(checks included), the index of the next unread bit of this core, and whether the
core has been interrupted. -/
structure St where
  /-- Operations charged so far by this core (excluding the reserve). -/
  spent : ℕ
  /-- Next unread bit of this core's bit sequence. -/
  bit : ℕ
  /-- Whether a check has refused a block. -/
  aborted : Bool

/-- The check-and-deduct before a block whose body costs `c`: refuse when
`spent + 4 + c + reserve > θ`.  Free (and a no-op) once the core is interrupted. -/
def guard (θ c : ℕ) (st : St) : Prog St :=
  if st.aborted then pure st else do
    let ok ← budgetCheck (decide (st.spent + opCost .budgetCheck + c + reserve ≤ θ))
    if ok then pure { st with spent := st.spent + opCost .budgetCheck + c }
    else pure { st with aborted := true }

/-- The body charge of a block given as (operation, multiplicity) pairs. -/
def bodyCost (ops : List (Op × ℕ)) : ℕ := (ops.map fun p => opCost p.1 * p.2).sum

/-- One block of a bounded core: the guard, then the block's charges. -/
def block (θ : ℕ) (ops : List (Op × ℕ)) (st : St) : Prog St := do
  let st' ← guard θ (bodyCost ops) st
  if st'.aborted then pure st' else do
    Charged.foldl (fun (_ : Unit) (p : Op × ℕ) => chargeN p.1 p.2) ops ()
    pure st'

/-- One random-bit trial, its own block: guard, then draw this core's next bit. -/
def bitTrial (θ : ℕ) (coins : Coins (ℕ × ℕ)) (core : ℕ) (st : St) : Prog (St × Bool) := do
  let st' ← guard θ (opCost .bitControl + opCost (.rand .flip)) st
  if st'.aborted then pure (st', false) else do
    let b ← drawBit coins (core, st'.bit)
    pure ({ st' with bit := st'.bit + 1 }, b)

/-- A bounded loop that stops as soon as `stop` holds of its state. -/
def loopUntil {α β : Type} (stop : β → Bool) (f : β → α → Prog β) (l : List α) (b : β) :
    Prog β :=
  Charged.foldlWhile (fun b a => if stop b then pure none else some <$> f b a) l b

/-- Read fresh bits until a `1` is drawn or `m` zeros have been read; return the number
of zeros read.  `J` of `chooseScale` is `j' − zeroRun j'` ("starts `J` at `j'` and
decrements it on each successive zero bit until `J = 0` or a `1` is drawn"), and an
occurrence is retained by `sample` iff `zeroRun m = m` ("its first `m` fresh bits are
all zero, stopping at the first `1`"). -/
def zeroRun (θ : ℕ) (coins : Coins (ℕ × ℕ)) (core m : ℕ) (st : St) : Prog (St × ℕ) := do
  let r ← loopUntil (fun (x : St × ℕ × Bool) => x.1.aborted || x.2.2)
    (fun (x : St × ℕ × Bool) (_ : ℕ) => do
      let (st', b) ← bitTrial θ coins core x.1
      pure (st', if b then x.2.1 else x.2.1 + 1, b))
    (List.range m) (st, 0, false)
  pure (r.1, r.2.1)

/-! ### Membership charts and tests (appendix) -/

/-- A membership chart: `T[A, i, j] = 1[A ⇒* a_i ⋯ a_j]`, positions 1-based. -/
abbrev Chart (N : Type) : Type := N → ℕ → ℕ → Bool

/-- A stored word of a sample `S_r(q)`: the word, its rate exponent (`p = 2^{-exp}`),
and its membership chart. -/
structure Rec (T N : Type) where
  /-- The word. -/
  word : List T
  /-- The rate exponent. -/
  exp : ℕ
  /-- The stored membership chart. -/
  chart : Chart N

/-- Chart entry lookup for the occurrence `w₁w₂` split at `k`: the left child's chart
if `j ≤ k`, the right child's if `i > k`, the temporary chart otherwise. -/
def look (r1 r2 : Rec T N) (k : ℕ) (temp : Chart N) (A : N) (i j : ℕ) : Bool :=
  if j ≤ k then r1.chart A i j else if k < i then r2.chart A (i - k) (j - k) else temp A i j

/-- Set one chart entry to `1`. -/
def setTrue [DecidableEq N] (c : Chart N) (A : N) (i j : ℕ) : Chart N :=
  fun B i' j' => if B = A ∧ i' = i ∧ j' = j then true else c B i' j'

/-- Compute the crossing cell `(i, j)` by `eq:chart-recurrence-new`: interval setup and
head initialisations, then for each binary rule a rule setup and rule/split tests over
`i ≤ i' < j` until the first success. -/
def fillCell [DecidableEq N] (θ : ℕ) (tb : Tables T N) (r1 r2 : Rec T N) (k : ℕ)
    (x : St × Chart N) (i j : ℕ) : Prog (St × Chart N) := do
  let st ← block θ [(.intervalSetup, 1), (.headInit, 1)] x.1
  let st ← Charged.foldl (fun (st : St) (_ : N) => block θ [(.headInit, 1)] st)
    (tb.heads.drop 1) st
  Charged.foldl (fun (y : St × Chart N) (ρ : BinRule N) => do
      let st ← block θ [(.ruleSetup, 1)] y.1
      if y.2 ρ.head i j then pure (st, y.2) else do
        let z ← loopUntil (fun (z : St × Bool) => z.1.aborted || z.2)
          (fun (z : St × Bool) (i' : ℕ) => do
            let st ← block θ [(.chartLookup, 2), (.ruleSplitTest, 1)] z.1
            pure (st, look r1 r2 k y.2 ρ.left i i' && look r1 r2 k y.2 ρ.right (i' + 1) j))
          (List.range' i (j - i)) (st, false)
        pure (z.1, if z.2 then setTrue y.2 ρ.head i j else y.2))
    tb.bins (st, x.2)

/-- Left generating split: fill crossing columns `front+1, …, upto`, each column's
rows `k, k−1, …, 1` in order.  The third component is the last filled column. -/
def fillCols [DecidableEq N] (θ : ℕ) (tb : Tables T N) (r1 r2 : Rec T N) (k upto : ℕ)
    (x : St × Chart N × ℕ) : Prog (St × Chart N × ℕ) := do
  let y ← loopUntil (fun (y : St × Chart N) => y.1.aborted)
    (fun (y : St × Chart N) (j : ℕ) =>
      loopUntil (fun (y : St × Chart N) => y.1.aborted)
        (fun (y : St × Chart N) (i : ℕ) => fillCell θ tb r1 r2 k y i j)
        (List.range' 1 k).reverse y)
    (List.range' (x.2.2 + 1) (upto - x.2.2)) (x.1, x.2.1)
  pure (y.1, y.2, max x.2.2 upto)

/-- Right generating split (the reflected scan): fill crossing rows `front−1, …, downto`,
each row's columns `k+1, …, ℓ` in order.  The third component is the last filled row. -/
def fillRows [DecidableEq N] (θ : ℕ) (tb : Tables T N) (r1 r2 : Rec T N) (k ℓ downto : ℕ)
    (x : St × Chart N × ℕ) : Prog (St × Chart N × ℕ) := do
  let y ← loopUntil (fun (y : St × Chart N) => y.1.aborted)
    (fun (y : St × Chart N) (i : ℕ) =>
      loopUntil (fun (y : St × Chart N) => y.1.aborted)
        (fun (y : St × Chart N) (j : ℕ) => fillCell θ tb r1 r2 k y i j)
        (List.range' (k + 1) (ℓ - k)) y)
    (List.range' downto (x.2.2 - downto)).reverse (x.1, x.2.1)
  pure (y.1, y.2, min x.2.2 downto)

/-- Test `e' = (A → B'C', k')` for the rules `rules` at split `k'`:
`T[B', 1, k'] ∧ T[C', k'+1, ℓ]`, one rule/split test each, until the first match. -/
def testRules (θ : ℕ) (r1 r2 : Rec T N) (k ℓ : ℕ) (temp : Chart N) (k' : ℕ)
    (rules : List (BinRule N)) (st : St) : Prog (St × Bool) :=
  loopUntil (fun (z : St × Bool) => z.1.aborted || z.2)
    (fun (z : St × Bool) (ρ : BinRule N) => do
      let st ← block θ [(.chartLookup, 2), (.ruleSplitTest, 1)] z.1
      pure (st, look r1 r2 k temp ρ.left 1 k' && look r1 r2 k temp ρ.right (k' + 1) ℓ))
    rules (st, false)

/-- State of the membership test: budget, whether an earlier decomposition matched,
the temporary chart, and its fill frontier. -/
structure TestSt (N : Type) where
  /-- Budget state. -/
  st : St
  /-- Whether some `e' ≺ e` generates the candidate. -/
  found : Bool
  /-- The temporary chart of crossing entries. -/
  temp : Chart N
  /-- Last filled column (left split) or row (right split). -/
  front : ℕ

/-- **The membership test of the appendix**, for the occurrence of `w₁w₂` supplied by
`e = (ρ, k)` at the state `(A, ·, ℓ)`.  Returns `true` iff `w₁w₂ ∉ ⋃_{e' ≺ e} L_{e'}(q)`
(canonical), and the temporary chart.  The procedure: candidate construction
(setup, `ℓ` symbol copies, `ℓ` directory initialisations); the preceding rules at
`k' = k` in the child charts; then, until the first match, `k'` moving from `k` toward
the midpoint on the same side, filling crossing columns (left) or rows (right) as
needed; then, if nothing matched, completing the chart and testing the earlier
opposite-side splits in `≺` order (left first on a tie).  `C_e(w)` is the charge of this
procedure. -/
def memTest [DecidableEq N] (θ : ℕ) (tb : Tables T N) (A : N) (ℓ : ℕ) (ρ : BinRule N)
    (k : ℕ) (r1 r2 : Rec T N) (st : St) : Prog (St × Bool × Chart N) := do
  -- candidate construction
  let st ← block θ [(.candidateSetup, 1)] st
  let st ← Charged.foldl (fun (st : St) (_ : ℕ) => block θ [(.copyOrInit, 1)] st)
    (List.range (2 * ℓ)) st
  let rulesA := tb.binsOf A
  let temp0 : Chart N := fun _ _ _ => false
  -- the preceding rules at the generating split (a prefix of `rulesA`, in rule order)
  let a ← testRules θ r1 r2 k ℓ temp0 k (rulesA.takeWhile fun ρ' => decide (ρ'.idx < ρ.idx)) st
  if a.2 then return (a.1, false, temp0)
  let isLeft : Bool := decide (2 * k ≤ ℓ)
  let x0 : TestSt N := { st := a.1, found := false, temp := temp0,
                         front := if isLeft then k else k + 1 }
  -- same-side splits, from `k` toward the midpoint
  let same : List ℕ :=
    if isLeft then List.range' (k + 1) (ℓ / 2 - k)
    else (List.range' (ℓ / 2 + 1) (k - 1 - ℓ / 2)).reverse
  let x1 ← loopUntil (fun (x : TestSt N) => x.st.aborted || x.found)
    (fun (x : TestSt N) (k' : ℕ) => do
      let y ← if isLeft then fillCols θ tb r1 r2 k k' (x.st, x.temp, x.front)
              else fillRows θ tb r1 r2 k ℓ (k' + 1) (x.st, x.temp, x.front)
      let st ← block θ [(.splitSetup, 1)] y.1
      let z ← testRules θ r1 r2 k ℓ y.2.1 k' rulesA st
      pure { st := z.1, found := z.2, temp := y.2.1, front := y.2.2 })
    same x0
  if x1.found then return (x1.st, false, x1.temp)
  -- complete the chart, then the earlier opposite-side splits in `≺` order
  let y ← if isLeft then fillCols θ tb r1 r2 k ℓ (x1.st, x1.temp, x1.front)
          else fillRows θ tb r1 r2 k ℓ 1 (x1.st, x1.temp, x1.front)
  let opp : List ℕ :=
    if isLeft then List.range' (ℓ / 2 + 1) (ℓ - k - 1 - ℓ / 2)
    else (List.range' (ℓ - k) (ℓ / 2 + 1 - (ℓ - k))).reverse
  let x2 ← loopUntil (fun (x : TestSt N) => x.st.aborted || x.found)
    (fun (x : TestSt N) (k' : ℕ) => do
      let st ← block θ [(.splitSetup, 1)] x.st
      let z ← testRules θ r1 r2 k ℓ x.temp k' rulesA st
      pure { x with st := z.1, found := z.2 })
    opp { x1 with st := y.1, temp := y.2.1, front := y.2.2 }
  pure (x2.st, !x2.found, x2.temp)

/-- Store the (complete) chart of a new sample word of length `ℓ`: per interval a setup,
per head entry a lookup-and-copy, and the row directory with its outer loop. -/
def storeChart (θ : ℕ) (tb : Tables T N) (ℓ : ℕ) (st : St) : Prog St := do
  let cells : List (ℕ × ℕ) :=
    (List.range' 1 ℓ).flatMap fun i => (List.range' i (ℓ + 1 - i)).map fun j => (i, j)
  let st ← loopUntil (fun (st : St) => st.aborted)
    (fun (st : St) (_ : ℕ × ℕ) => do
      let st ← block θ [(.chartCellCopy, 1)] st
      Charged.foldl (fun (st : St) (_ : N) => block θ [(.chartEntryCopy, 1)] st) tb.heads st)
    cells st
  Charged.foldl (fun (st : St) (_ : ℕ) => block θ [(.chartDirectory, 1)] st)
    (List.range (ℓ + 1)) st

/-- The chart of a terminal word `a`: `T[B, 1, 1] = 1[B → a ∈ R]`, one head entry per
rule head and one scan step per terminal rule. -/
def terminalChart [DecidableEq T] (θ : ℕ) (tb : Tables T N) (a : T) (st : St) :
    Prog (St × Chart N) := do
  let st ← Charged.foldl (fun (st : St) (_ : N) => block θ [(.termChartEntry, 1)] st)
    tb.heads st
  let st ← Charged.foldl (fun (st : St) (_ : N × T) => block θ [(.termChartEntry, 1)] st)
    tb.leaves st
  pure (st, fun B i j => decide (i = 1 ∧ j = 1) && decide (a ∈ tb.leavesOf B))

/-! ### `sample` and `chooseScale` -/

/-- One repetition's samples: `S_r(q)` for `q = (A, [α+1, α+ℓ])` is `smp A α ℓ`. -/
abbrev Samples (T N : Type) : Type := N → ℕ → ℕ → List (Rec T N)

/-- `sample(q, t, r)` at a terminal state `q = (A, [α+1, α+1])`, `t = κ₁/|L(q)|`: each
`a` with `A → a ∈ R` is retained independently with probability
`round(t) = 2^{-termExp A}`, by a zero-bit test (Lines `ln:sample-terminal` …). -/
def terminalSample [DecidableEq T] (θ : ℕ) (tb : Tables T N) (coins : Coins (ℕ × ℕ))
    (core : ℕ) (A : N) (st : St) : Prog (St × List (Rec T N)) := do
  let e := tb.termExp A
  loopUntil (fun (x : St × List (Rec T N)) => x.1.aborted)
    (fun (x : St × List (Rec T N)) (a : T) => do
      let st ← block θ [(.pairVisit, 1)] x.1
      let (st, z) ← zeroRun θ coins core e st
      if z = e then do
        let (st, c) ← terminalChart θ tb a st
        pure (st, x.2 ++ [{ word := [a], exp := e, chart := c }])
      else pure (st, x.2))
    (tb.leavesOf A) (st, [])

/-- `Dec(q)` candidates of a state with head `A` and length `ℓ`: rule order, then
split order.  Productivity of the children is tested in the loop (`E(B,k)E(C,ℓ−k)`). -/
def decompList (tb : Tables T N) (A : N) (ℓ : ℕ) : List (BinRule N × ℕ) :=
  (tb.binsOf A).flatMap fun ρ => (List.range' 1 (ℓ - 1)).map fun k => (ρ, k)

/-- A bucket record of `chooseScale`: the decomposition and the two child records. -/
structure Occ (T N : Type) where
  /-- The rule of `e`. -/
  rule : BinRule N
  /-- The split of `e`. -/
  k : ℕ
  /-- The left child record (`w₁`). -/
  r1 : Rec T N
  /-- The right child record (`w₂`). -/
  r2 : Rec T N

/-- State of the bucket scan of `chooseScale`. -/
structure ScanSt where
  /-- Budget state. -/
  st : St
  /-- The counter `C`. -/
  C : ℕ
  /-- Index of the current scale `t` (`t = t_{this}`). -/
  t : ℕ
  /-- Whether `C > 4 κ_ℓ C̄(q)` has occurred. -/
  stop : Bool

/-- **`chooseScale(q, r)`** (Algorithm `alg:choose-scale`) at the internal state
`q = (A, [α+1, α+ℓ])`, returning the grid index `j` of the chosen scale `t_j`. -/
def chooseScale [DecidableEq N] (θ : ℕ) (tb : Tables T N) (coins : Coins (ℕ × ℕ))
    (core : ℕ) (smp : Samples T N) (A : N) (α ℓ : ℕ) (st : St) : Prog (St × ℕ) := do
  -- L1-L2: grid, weighted cost bound, counter, empty buckets
  let jmax := ℓ * tb.jstep
  let cbar := 256 * (tb.g + tb.rA A ^ 2) * ℓ ^ 2
  let limit := 4 * tb.kappa ℓ * cbar
  let st ← Charged.foldl (fun (st : St) (_ : ℕ) => block θ [(.bucketHeader, 1)] st)
    (List.range (jmax + 1)) st
  let empty : ℕ → List (Occ T N) := fun _ => []
  -- L3-L6: draw the first retained stage of every available occurrence; head insertion
  let b ← loopUntil (fun (x : St × (ℕ → List (Occ T N))) => x.1.aborted)
    (fun (x : St × (ℕ → List (Occ T N))) (e : BinRule N × ℕ) => do
      let st ← block θ [(.loopBlock, 1)] x.1
      let ρ := e.1
      let k := e.2
      if tb.prod ρ.left k && tb.prod ρ.right (ℓ - k) then
        let d := min k (ℓ - k)
        loopUntil (fun (x : St × (ℕ → List (Occ T N))) => x.1.aborted)
          (fun (x : St × (ℕ → List (Occ T N))) (r1 : Rec T N) =>
            loopUntil (fun (x : St × (ℕ → List (Occ T N))) => x.1.aborted)
              (fun (x : St × (ℕ → List (Occ T N))) (r2 : Rec T N) => do
                let st ← block θ [(.pairVisit, 1)] x.1
                let j' := jmax - (tb.logk ℓ d + r1.exp + r2.exp)
                let (st, z) ← zeroRun θ coins core j' st
                let J := j' - z
                let st ← block θ [(.bucketInsert, 1)] st
                let o : Occ T N := { rule := ρ, k := k, r1 := r1, r2 := r2 }
                pure (st, fun i => if i = J then o :: x.2 i else x.2 i))
              (smp ρ.right (α + k) (ℓ - k)) x)
          (smp ρ.left α k) (st, x.2)
      else pure (st, x.2))
    (decompList tb A ℓ) (st, empty)
  -- L7-L14: scan buckets `0, …, jmax`; stop as soon as `C > 4 κ_ℓ C̄(q)`
  let s ← loopUntil (fun (s : ScanSt) => s.st.aborted || s.stop)
    (fun (s : ScanSt) (j : ℕ) => do
      let st ← block θ [(.bucketHeader, 1)] s.st
      let s' ← loopUntil (fun (s : ScanSt) => s.st.aborted || s.stop)
        (fun (s : ScanSt) (o : Occ T N) => do
          let st ← block θ [(.recordTraverse, 1)] s.st
          let before := st.spent
          let (st, canon, _) ← memTest θ tb A ℓ o.rule o.k o.r1 o.r2 st
          let cost := st.spent - before
          let st ← block θ [(.counterUpdate, 1)] st
          let C := s.C + (if canon then cbar * min o.k (ℓ - o.k) else cost)
          pure { s with st := st, C := C, stop := decide (limit < C) })
        (b.2 j) { s with st := st }
      if s'.stop then pure s' else pure { s' with t := j })
    (List.range (jmax + 1)) { st := b.1, C := 0, t := 0, stop := false }
  pure (s.st, s.t)

/-- **`sample(q, t_j, r)`** (Algorithm `alg:sample-new`, internal branch) at
`q = (A, [α+1, α+ℓ])`: for each decomposition and child pair, retain the occurrence by a
fresh zero-bit test of length `max{0, j' − j}` (probability `a/(p₁p₂)`), and if it is
retained and canonical, add `w₁w₂` with rate exponent `max(jmax − j − L, e₁ + e₂)` and
its stored chart. -/
def sampleInternal [DecidableEq N] (θ : ℕ) (tb : Tables T N) (coins : Coins (ℕ × ℕ))
    (core : ℕ) (smp : Samples T N) (A : N) (α ℓ j : ℕ) (st : St) :
    Prog (St × List (Rec T N)) := do
  let jmax := ℓ * tb.jstep
  loopUntil (fun (x : St × List (Rec T N)) => x.1.aborted)
    (fun (x : St × List (Rec T N)) (e : BinRule N × ℕ) => do
      let st ← block θ [(.loopBlock, 1)] x.1
      let ρ := e.1
      let k := e.2
      if tb.prod ρ.left k && tb.prod ρ.right (ℓ - k) then
        let L := tb.logk ℓ (min k (ℓ - k))
        loopUntil (fun (x : St × List (Rec T N)) => x.1.aborted)
          (fun (x : St × List (Rec T N)) (r1 : Rec T N) =>
            loopUntil (fun (x : St × List (Rec T N)) => x.1.aborted)
              (fun (x : St × List (Rec T N)) (r2 : Rec T N) => do
                let st ← block θ [(.pairVisit, 1)] x.1
                let j' := jmax - (L + r1.exp + r2.exp)
                let m := j' - j
                let (st, z) ← zeroRun θ coins core m st
                if z = m then do
                  let (st, canon, temp) ← memTest θ tb A ℓ ρ k r1 r2 st
                  if canon then do
                    let st ← storeChart θ tb ℓ st
                    let w : Rec T N := { word := r1.word ++ r2.word,
                                         exp := max (jmax - j - L) (r1.exp + r2.exp),
                                         chart := look r1 r2 k temp }
                    pure (st, x.2 ++ [w])
                  else pure (st, x.2)
                else pure (st, x.2))
              (smp ρ.right (α + k) (ℓ - k)) x)
          (smp ρ.left α k) (st, x.2)
      else pure (st, x.2))
    (decompList tb A ℓ) (st, [])

/-! ### The core and the algorithm -/

/-- One repetition `r` of `countCFGcore` (`ln:core-order` through `ln:core-count`): productive states bottom-up by
length, scale and sample at each, then the weighted root count `Y_r(q_*)` (as a
natural number: the sum of `2^{exp}` over the root sample). -/
def repetition [DecidableEq T] [DecidableEq N] (θ : ℕ) (tb : Tables T N)
    (coins : Coins (ℕ × ℕ)) (core : ℕ) (S : N) (st : St) : Prog (St × ℕ) := do
  let n := tb.n
  let empty : Samples T N := fun _ _ _ => []
  let x ← loopUntil (fun (x : St × Samples T N) => x.1.aborted)
    (fun (x : St × Samples T N) (ℓ : ℕ) =>
      loopUntil (fun (x : St × Samples T N) => x.1.aborted)
        (fun (x : St × Samples T N) (α : ℕ) =>
          loopUntil (fun (x : St × Samples T N) => x.1.aborted)
            (fun (x : St × Samples T N) (A : N) => do
              let st ← block θ [(.loopBlock, 1)] x.1
              if tb.prod A ℓ then do
                let (st, recs) ← if ℓ = 1 then terminalSample θ tb coins core A st
                  else do
                    let (st, j) ← chooseScale θ tb coins core x.2 A α ℓ st
                    sampleInternal θ tb coins core x.2 A α ℓ j st
                pure (st, fun B a m => if B = A ∧ a = α ∧ m = ℓ then recs else x.2 B a m)
              else pure (st, x.2))
            tb.heads x)
        (List.range (n + 1 - ℓ)) x)
    (List.range' 1 n) (st, empty)
  -- Root sum (`ln:core-count`): `Y_r(q_*) = Σ_{w ∈ S_r(q_*)} 1/p_r(w, q_*)`
  let st ← block θ [(.rootWord, n)] x.1
  loopUntil (fun (y : St × ℕ) => y.1.aborted)
    (fun (y : St × ℕ) (w : Rec T N) => do
      let st ← block θ [(.rootWord, n)] y.1
      pure (st, y.2 + 2 ^ w.exp))
    (x.2 S 0 n) (st, 0)

/-- **`countCFGcore(G, n, n_r, θ)`** with the operation limit `θ = tb.theta`
(Algorithm `alg:core-new`), as core number `i` (it reads the bits `(i, ·)`).  Returns
the numerator `Σ_r Y_r(q_*)` of its output over the denominator `n_r`, or `0` if a
budget check refused a block. -/
def core [DecidableEq T] [DecidableEq N] (tb : Tables T N) (coins : Coins (ℕ × ℕ))
    (i nr : ℕ) (S : N) : Prog ℕ := do
  let θ := tb.theta
  let x ← loopUntil (fun (x : St × ℕ) => x.1.aborted)
    (fun (x : St × ℕ) (_ : ℕ) => do
      let (st, Y) ← repetition θ tb coins i S x.1
      pure (st, x.2 + Y))
    (List.range nr) ({ spent := 0, bit := 0, aborted := false }, 0)
  if x.1.aborted then do
    charge .abortExit
    pure 0
  else do
    charge .coreExit
    pure x.2

/-- **`countCFG(G, n, ε, δ)`** (Algorithm `alg:counter-new`), with `n_r = nr` and
`n_s = ns` supplied as integers.  Returns the estimate `est`. -/
def countCFG [Fintype T] [Fintype N] [DecidableEq T] [DecidableEq N]
    (G : CNFGrammar T N) (n nr ns : ℕ) (coins : Coins (ℕ × ℕ)) : Prog ℚ := do
  -- Lines 1, 3, 4: shared setup
  let tb ← setup G n nr
  -- Line 2
  let nonempty ← tableRead (tb.prod G.start n)
  if !nonempty then return 0
  -- Line 5: `n_s` bounded cores; each numerator copied for the median
  let nums ← Charged.repeatFor (fun (i : ℕ) (acc : List ℕ) => do
      let num ← core tb coins i nr G.start
      chargeN .copyWord (4 * n)
      pure (acc ++ [num])) ns []
  -- Line 6: the `⌈n_s/2⌉`-th smallest output (common denominator `n_r`)
  let med ← selectRank ((ns + 1) / 2 - 1) (4 * n) nums
  pure ((med : ℚ) / (nr : ℚ))

end

end CFG.Program

#programSeal CFG.Program
#executableModule CFG.Model.Program
#surplusIn CFG.Model.Program from CFG.Program.countCFG
  CFG.Program.coreLimit
