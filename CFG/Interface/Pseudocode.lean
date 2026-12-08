import CFG.Interface.Encoding
import CFG.Model.Run
import Mathlib.Data.Int.Log
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Fintype.Pi

/-!
# Interface/Pseudocode: `countCFG` as mathematics on `Finset` and `PMF`

The paper's algorithm `countCFG(G, n, ε, δ)` (Algorithm `alg:counter-new`)
with `countCFGcore` (`alg:core-new`),
`chooseScale` (`alg:choose-scale`), `sample` (`alg:sample-new`) and the
productivity table, written for the **answer
object**: the law of the estimate `est`.  Time is not modelled here; it is an operator
on `Model/Program.lean` (`Charged.steps rate`), and nothing in this file holds a cost.

## Why there are two definitions

`Program.countCFG` holds each sample `S_r(q)` as an insertion-ordered `List` of records
(word, rate exponent, membership chart), because the algorithm's expensive operation
*is* the iteration over those lists — over child-sample pairs, over bucket records, over
chart cells — and that iteration is the cost worth getting right.  Such a list is not
extensional: two runs that store the same words with the same rates in different
orders, or carry different (but equally correct) chart functions, are different terms.
The correctness argument (`lem:unbiased-atoms-new`, `lem:joint-block-new`,
`lem:count-success-new`, `prop:intersection-tail`) compares laws of *sets* of stored
(word, exponent) pairs.  So here a sample is a `Finset (List T × ℕ)`: the quotient the
argument needs, with orders, charts and charges forgotten.  Every random choice is a
fresh draw from fair bits (`Run.fairBit`, the law `Model/Run.lean` gives the tape),
realised by the paper's zero-bit runs (`allZeros`, `firstStage`); draws are made lazily,
where the program reads its tape in a fixed order — the same distribution, a bridge
obligation.

Paper positions are one-based and inclusive. The argument `α` is the number of letters before the interval.

## Correspondence ledger

| paper (restatement `algorithmTranscript`) | pseudocode | program |
|---|---|---|
| countCFG L1 (`ln:counter-productivity`): `g`, `E ← productive(G,n)` | `CNFGrammar.size`, `productive` (= `1[L_ℓ(A) ≠ ∅]`) | `Program.setup` (`Tables.g`, `Tables.prod`) |
| countCFG L2 (`ln:counter-empty`): `if E(S,n)=0 return 0` | `countCFG` (`if productive … else pure 0`) | `Program.countCFG` (`tableRead`) |
| countCFG L3 (`ln:counter-parameters`): `n_r, n_s, θ` | arguments `nr ns`, `countCFGLaw` (via `Run.repetitions`, `Run.cores`); `θ = Program.coreLimit` | `Run.cfgLaw`, `Program.coreLimit` |
| countCFG L4 (`ln:counter-scales`): `κ_ℓ` | `kappa` (least `z` with `ℓz² ≥ 2^10 n³`) | `Program.leastKappa`, `Tables.kappa` |
| countCFG L5 (`ln:counter-cores`): `n_s` independent cores | `countCFG` (`List.mapM` of i.i.d. draws of `core`); `boundedCore` | `Program.countCFG` (`repeatFor`), `Program.core` |
| countCFG L6 (`ln:counter-median`): `median` | `median` (sorted index `(k+1)/2 − 1`) | `Operations.selectRank`, then `/ nr` |
| core root `q_* = (S,[1,n])` | `rootCount` (reads `smp S 0 n`) | `Program.repetition` |
| core loop (`ln:core-order`) | `repetition`, `productiveHeads` | `Program.repetition` |
| core scale (`ln:core-scale`) | `terminalExp` (`ℓ = 1`), `chooseScale` (`ℓ > 1`), `sampleState` | `Tables.termExp`, `Program.chooseScale` |
| core sample (`ln:core-stored`) | `terminalSample`, `sampleInternal` | `Program.terminalSample`, `Program.sampleInternal` |
| root sum (`ln:core-count`) | `rootCount` | `Program.repetition` (root sum of `2^exp`) |
| core output (`ln:core-output`) | `coreSum` (numerator), `/ nr` in `countCFG` | `Program.core`, `Program.countCFG` |
| core operation limit `θ` | **not expressible here** (see the gap below); `boundedCore` reads it from the program | `Program.guard`, `Program.block`, `Program.core` |
| chooseScale L1-L2 (`ln:choose-grid`) | `jmax`, `grid`, `cbar`, `chooseScale` (`limit`) | `Program.chooseScale` |
| chooseScale L3-L6 (`ln:choose-pairs`, `ln:choose-first-stage`) | `occurrences`, `firstStage`, `stageCap`, `drawEach` | `Program.chooseScale` (`zeroRun` from `j'`, head insertion) |
| chooseScale L7-L14 (`ln:choose-scan` … `ln:choose-last`) | `scanScale`, `scanCharge` | `Program.chooseScale` (bucket scan, counter `C`) |
| sample terminal branch | `terminalSample`, `terminalExp` | `Program.terminalSample` |
| sample internal branch (`ln:sample-rate`, `ln:sample-retain`, `ln:sample-filter`) | `sampleInternal`, `retainExp`, `storeExp`, `Canonical` | `Program.sampleInternal`, `Program.memTest` |
| `productive(G,n)` | `productive` (its value) | `Program.setup` (the DP) |
| membership test / chart, `C_e(w)` | `Canonical` (its Boolean), `testCost` (its charge, read from the program), `trueChart` | `Program.memTest`, `look`, `fillCell`, `testRules` |
| `round` | `roundDown`, `rdExp` (`roundDown t = 2^{-rdExp t}` for `t > 0`) | exponents in `Program` |

## Gaps

* **Interface gap — the operation limit.**  A bounded core returns 0 when its next operation block would
  exceed `θ`.  That is a branch on the run's running
  operation count, and its outcome depends on details this file quotients away (the
  number of bit trials of every rejected zero-bit run, the work skipped after
  `chooseScale` stops).  A set-level model could express it only by carrying a meter,
  which this file must not do.  So `coreSum` implements `alg:core-new` without the
  limit check, and the bounded core's law is read from the program (`boundedCore`).
  `countCFG` takes the per-core law as its argument, and `countCFGLaw` instantiates it
  with `boundedCore`.  Relating `boundedCore` to `coreSum` (core output `= 0` on an
  interrupted run and the uninterrupted value otherwise, on one tape) is exactly the
  paper's coupling in the proof of `thm:main-new` and belongs to `Analysis/`.
* **`C_e(w)` is read from the program.**  The counter `C` of `chooseScale` adds `C_e(w)`
  — by definition the charge of the appendix's membership-test procedure — for a rejected
  occurrence.  `testCost` is that charge: the `spent` increase of `Program.memTest`, started
  from an empty budget, on records whose charts are the true charts `trueChart`.  It equals
  the program's `C_e(w)` whenever the program's charts are correct and the core is not
  interrupted (if the test does not fit in the budget from `spent = s`, the program core is
  interrupted, and the test from `spent = 0` charges the same as from `s` whenever it fits).
* **Values, not procedures, for shared tables.**  `productive`, `kappa`, `terminalExp`
  are the paper's values; the program computes them by dynamic programming, binary-search
  formulas and `Nat.clog`.  Their agreement is a bridge obligation.
* No `MODEL:` gap was found: every step of the `algorithmTranscript` is present in
  `Model/Program.lean`, and the orders it fixes (`≺` predecessors tested by `memTest`,
  scan index returned by `chooseScale`) agree with the paper on the answer object.

## Bridge obligations this file creates (not proved here)

* `Interface.tables G n nr`: `prod A ℓ ↔ productive G A ℓ` (`1 ≤ ℓ ≤ n`), `kappa ℓ = kappa n ℓ`,
  `termExp A = terminalExp G n A` (productive `A`), `logk ℓ d = ⌊log₂(κ_ℓ/d)⌋`.
* `Program.memTest`'s Boolean is `Canonical` (with correct child charts), and the chart it
  leaves for a stored word is `trueChart`.
* `Program.chooseScale`'s returned index is `scanScale` of the bucket sums (stopping
  mid-bucket changes only the cost); `Program.sampleInternal`, `Program.terminalSample`
  store exactly the image of the retained canonical occurrences.
* The lazy, order-free draws here have the law of the program's tape reads in its order.
* `median (xs.map (· / nr)) = (selectRank … xs) / nr` (monotone division).
-/

set_option autoImplicit false

namespace CFG.Pseudocode

open Arlib.Computation (Charged Coins)
open CFG.Model.Operations
open scoped ENNReal

section

variable {T N : Type}

/-! ## Languages and the productivity table -/

/-- `A ⇒*_G w`, Mathlib's derivation relation of
`G.toCFG` from the one-symbol string `A`. -/
def Derives [DecidableEq T] [DecidableEq N] (G : CNFGrammar T N) (A : N) (w : List T) : Prop :=
  G.toCFG.Derives [Symbol.nonterminal A] (w.map Symbol.terminal)

/-- All words of length `ℓ` over `Σ = T`. -/
noncomputable def words [Fintype T] [DecidableEq T] (ℓ : ℕ) : Finset (List T) :=
  (Finset.univ : Finset (Fin ℓ → T)).image List.ofFn

open Classical in
/-- `L_ℓ(A) = {w ∈ Σ^ℓ : A ⇒*_G w}`; for an interval state `q = (A, [α+1, α+ℓ])`,
`L(q) = L_ℓ(A)` and `N(q) = |L(q)|`. -/
noncomputable def lang [Fintype T] [DecidableEq T] [DecidableEq N] (G : CNFGrammar T N)
    (A : N) (ℓ : ℕ) : Finset (List T) :=
  (words ℓ).filter fun w => Derives G A w

/-- The productivity table `E(A, ℓ) = 1[L_ℓ(A) ≠ ∅]` gives the value
of `productive(G,n)`. -/
def productive [Fintype T] [DecidableEq T] [DecidableEq N] (G : CNFGrammar T N)
    (A : N) (ℓ : ℕ) : Prop :=
  (lang G A ℓ).Nonempty

noncomputable instance [Fintype T] [DecidableEq T] [DecidableEq N] (G : CNFGrammar T N)
    (A : N) (ℓ : ℕ) : Decidable (productive G A ℓ) :=
  inferInstanceAs (Decidable (lang G A ℓ).Nonempty)

/-- The productive heads of length `ℓ` (the states of `Q_ℓ` at each start `α`), in a
fixed order.  The paper allows any order within a layer. -/
noncomputable def productiveHeads [Fintype T] [Fintype N] [DecidableEq T] [DecidableEq N]
    (G : CNFGrammar T N) (ℓ : ℕ) : List N :=
  (Finset.univ.filter fun A => productive G A ℓ).toList

/-! ## Decompositions, `≺`, canonicity -/

/-- A decomposition `e = (A → BC, k)` of a state with head `A`: the binary rule, with its
position `idx` in the rule order, and the split `k`. -/
structure Decomp (N : Type) where
  /-- Position of the rule `A → BC` in `G.rules`. -/
  idx : ℕ
  /-- `A`. -/
  head : N
  /-- `B`. -/
  left : N
  /-- `C`. -/
  right : N
  /-- The split `k`, `1 ≤ k < ℓ`. -/
  k : ℕ
  deriving DecidableEq

/-- `r_A`: the number of binary rules with head `A`. -/
def rA (G : CNFGrammar T N) [DecidableEq N] (A : N) : ℕ :=
  ((Program.binRules G.rules).filter fun ρ => decide (ρ.head = A)).length

/-- `Dec(q)` for `q = (A, [α+1, α+ℓ])`: binary rules `A → BC` (rule order) and splits
`1 ≤ k < ℓ` (split order) with `E(B,k) E(C,ℓ−k) = 1`. -/
noncomputable def decomps [Fintype T] [DecidableEq T] [DecidableEq N] (G : CNFGrammar T N)
    (A : N) (ℓ : ℕ) : List (Decomp N) :=
  ((Program.binRules G.rules).filter fun ρ => decide (ρ.head = A)).flatMap fun ρ =>
    ((List.range' 1 (ℓ - 1)).filter fun k =>
        decide (productive G ρ.left k ∧ productive G ρ.right (ℓ - k))).map fun k =>
      { idx := ρ.idx, head := ρ.head, left := ρ.left, right := ρ.right, k := k }

/-- `d_e(q) = min{k, |q| − k}`, the smaller child's length. -/
def dLen (ℓ : ℕ) (e : Decomp N) : ℕ := min e.k (ℓ - e.k)

/-- Side of a decomposition: `0` for the left side (`k ≤ |q|/2`), `1` for the right. -/
def side (ℓ : ℕ) (e : Decomp N) : ℕ := if 2 * e.k ≤ ℓ then 0 else 1

/-- The order `≺` on `Dec(q)`: decreasing
`d_e(q)`, then the left side before the right, then rule order. -/
def Prec (ℓ : ℕ) (e' e : Decomp N) : Prop :=
  dLen ℓ e < dLen ℓ e' ∨
    (dLen ℓ e' = dLen ℓ e ∧ (side ℓ e' < side ℓ e ∨ (side ℓ e' = side ℓ e ∧ e'.idx < e.idx)))

/-- `L_e(q) = L(q₁) · L(q₂)` for `e = (A → BC, k)` at length `ℓ`. -/
noncomputable def langDec [Fintype T] [DecidableEq T] [DecidableEq N] (G : CNFGrammar T N)
    (ℓ : ℕ) (e : Decomp N) : Finset (List T) :=
  ((lang G e.left e.k) ×ˢ (lang G e.right (ℓ - e.k))).image fun p => p.1 ++ p.2

/-- `w ∉ ⋃_{e' ≺ e} L_{e'}(q)`: the occurrence `(e, w)` is canonical.  This is what the
appendix's membership test decides, against the full languages. -/
def Canonical [Fintype T] [DecidableEq T] [DecidableEq N] (G : CNFGrammar T N)
    (A : N) (ℓ : ℕ) (e : Decomp N) (w : List T) : Prop :=
  ∀ e' ∈ decomps G A ℓ, Prec ℓ e' e → w ∉ langDec G ℓ e'

/-! ## Parameters and rates -/

/-- The paper’s `round(t) = min{1, 2^{⌊log₂ t⌋}}`. -/
noncomputable def roundDown (t : ℚ) : ℚ := min 1 ((2 : ℚ) ^ Int.log 2 t)

/-- The rate exponent of `roundDown(t)`: for `t > 0`, `roundDown(t) = 2^{-rdExp t}`
(the appendix stores every rate as such an exponent). -/
noncomputable def rdExp (t : ℚ) : ℕ := (-Int.log 2 t).toNat

/-- `κ_ℓ = ⌈32n√(n/ℓ)⌉`, as the least `z` with `ℓ z² ≥ 2^10 n³` (Line 4). -/
noncomputable def kappa (n ℓ : ℕ) : ℕ := sInf {z : ℕ | 2 ^ 10 * n ^ 3 ≤ ℓ * z ^ 2}

/-- `j_max(ℓ) = ℓ ⌈log₂ |Σ|⌉`. -/
def jmax (T : Type) [Fintype T] (ℓ : ℕ) : ℕ := ℓ * Nat.clog 2 (Fintype.card T)

/-- The grid scale `t_j = κ_ℓ 2^{j − j_max}`. -/
noncomputable def grid (T : Type) [Fintype T] (n ℓ j : ℕ) : ℚ :=
  (kappa n ℓ : ℚ) * (2 : ℚ) ^ ((j : ℤ) - (jmax T ℓ : ℤ))

/-- `C̄(q) = 256 (g + r_A²) |q|²`. -/
def cbar [Fintype T] [Fintype N] [DecidableEq N] (G : CNFGrammar T N) (A : N) (ℓ : ℕ) : ℕ :=
  256 * (G.size + rA G A ^ 2) * ℓ ^ 2

/-! ## Samples and occurrences -/

/-- A stored sample `S_r(q)` with its rates: pairs `(w, e)` with `p_r(w, q) = 2^{-e}`. -/
abbrev Sample (T : Type) : Type := Finset (List T × ℕ)

/-- One repetition's samples, `S_r(q)` for `q = (A, [α+1, α+ℓ])` being `smp A α ℓ`. -/
abbrev Samples (T N : Type) : Type := N → ℕ → ℕ → Sample T

/-- An available occurrence at an internal state: a decomposition `e` and stored child
words `w₁ ∈ S_r(q₁)`, `w₂ ∈ S_r(q₂)` with their rate exponents. -/
structure Occ (T N : Type) where
  /-- The decomposition. -/
  e : Decomp N
  /-- `w₁`. -/
  w1 : List T
  /-- Exponent of `p_r(w₁, q₁)`. -/
  e1 : ℕ
  /-- `w₂`. -/
  w2 : List T
  /-- Exponent of `p_r(w₂, q₂)`. -/
  e2 : ℕ
  deriving DecidableEq

/-- The word `w = w₁w₂` of an occurrence. -/
def Occ.word (o : Occ T N) : List T := o.w1 ++ o.w2

/-- The available occurrences at `q = (A, [α+1, α+ℓ])`: `e ∈ Dec(q)` and
`w₁w₂ ∈ S_r(q₁) · S_r(q₂)` (chooseScale L3, sample L5). -/
noncomputable def occurrences [Fintype T] [DecidableEq T] [DecidableEq N]
    (G : CNFGrammar T N) (smp : Samples T N) (A : N) (α ℓ : ℕ) : Finset (Occ T N) :=
  (decomps G A ℓ).toFinset.biUnion fun e =>
    ((smp e.left α e.k) ×ˢ (smp e.right (α + e.k) (ℓ - e.k))).image fun p =>
      { e := e, w1 := p.1.1, e1 := p.1.2, w2 := p.2.1, e2 := p.2.2 }

/-- `j'`: the first grid index at which the occurrence is retained with probability `1`.
`Pr[J ≤ j] = roundDown(t_j/(d_e p₁ p₂)) = 2^{-(j' − j)}`, and `j' = rdExp(t_0/(d_e p₁ p₂))`. -/
noncomputable def stageCap (T : Type) [Fintype T] (n ℓ : ℕ) {N : Type} (o : Occ T N) : ℕ :=
  rdExp (grid T n ℓ 0 * (2 : ℚ) ^ (o.e1 + o.e2) / (dLen ℓ o.e : ℚ))

/-- Number of fresh zero bits that retain an occurrence in `sample(q, t_j, r)`:
`a/(p₁p₂) = roundDown(t_j/(d_e p₁ p₂)) = 2^{-retainExp}` (`max{0, j' − j}`). -/
noncomputable def retainExp (T : Type) [Fintype T] (n ℓ : ℕ) {N : Type} (o : Occ T N) (j : ℕ) :
    ℕ :=
  rdExp (grid T n ℓ j * (2 : ℚ) ^ (o.e1 + o.e2) / (dLen ℓ o.e : ℚ))

/-- Exponent of the stored rate `a = min{roundDown(t_j/d_e(q)), p₁p₂}`. -/
noncomputable def storeExp (T : Type) [Fintype T] (n ℓ : ℕ) {N : Type} (o : Occ T N) (j : ℕ) :
    ℕ :=
  max (rdExp (grid T n ℓ j / (dLen ℓ o.e : ℚ))) (o.e1 + o.e2)

/-- Exponent of `roundDown(κ₁/|L(q)|)` at a terminal state with head `A`. -/
noncomputable def terminalExp [Fintype T] [DecidableEq T] [DecidableEq N]
    (G : CNFGrammar T N) (n : ℕ) (A : N) : ℕ :=
  rdExp ((kappa n 1 : ℚ) / ((lang G A 1).card : ℚ))

/-! ## Fair-bit draws (zero-bit realisations) -/

/-- `true` iff `m` fresh fair bits are all `0` (stopping at the first `1`): probability
`2^{-m}`.  The retention test of `sample`. -/
noncomputable def allZeros : ℕ → PMF Bool
  | 0 => pure true
  | m + 1 => do
      let b ← Run.fairBit
      if b then pure false else allZeros m

/-- The first retained stage `J`, started at `j'` and decremented on each fresh `0` bit
until `J = 0` or a `1` is drawn: `Pr[J ≤ j] = 2^{-(j' − j)}` for `j ≤ j'`. -/
noncomputable def firstStage : ℕ → PMF ℕ
  | 0 => pure 0
  | m + 1 => do
      let b ← Run.fairBit
      if b then pure (m + 1) else firstStage m

/-- Independent draws `μ i` for every `i ∈ s` (fresh bits each); `b₀` off `s`.  The
order of `s.toList` does not affect the law. -/
noncomputable def drawEach {ι β : Type} [DecidableEq ι] (s : Finset ι) (μ : ι → PMF β)
    (b₀ : β) : PMF (ι → β) :=
  s.toList.foldlM (fun f i => do
      let b ← μ i
      pure (Function.update f i b)) fun _ => b₀

/-- The members of `s` kept by independent Boolean draws `μ i` (fresh bits each). -/
noncomputable def keepEach {ι : Type} [DecidableEq ι] (s : Finset ι) (μ : ι → PMF Bool) :
    PMF (Finset ι) :=
  s.toList.foldlM (fun acc i => do
      let b ← μ i
      pure (if b then insert i acc else acc)) ∅

/-! ## `chooseScale` -/

open Classical in
/-- The chart of a stored word as the paper defines it, `T[B, i, j] = 1[B ⇒* a_i ⋯ a_j]`
(1-based, `false` outside `1 ≤ i ≤ j ≤ |w|`). -/
noncomputable def trueChart [DecidableEq T] [DecidableEq N] (G : CNFGrammar T N) (w : List T) :
    Program.Chart N := fun B i j =>
  decide (1 ≤ i ∧ i ≤ j ∧ j ≤ w.length ∧ Derives G B ((w.drop (i - 1)).take (j + 1 - i)))

/-- `C_e(w)`: the word operations charged by the appendix's membership test for the
occurrence `o` at the state with head `A` and length `ℓ` — the increase of the budget
counter `spent` across `Program.memTest`, started from an empty budget, on child records
carrying their true charts.  (Read from the program: this is the paper's definition of
`C_e(w)`; see the module docstring.) -/
noncomputable def testCost [Fintype T] [Fintype N] [DecidableEq T] [DecidableEq N]
    (G : CNFGrammar T N) (n nr : ℕ) (A : N) (ℓ : ℕ) (o : Occ T N) : ℕ :=
  let tb := Interface.tables G n nr
  ((Program.memTest tb.theta tb A ℓ
      { idx := o.e.idx, head := o.e.head, left := o.e.left, right := o.e.right } o.e.k
      { word := o.w1, exp := o.e1, chart := trueChart G o.w1 }
      { word := o.w2, exp := o.e2, chart := trueChart G o.w2 }
      { spent := 0, bit := 0, aborted := false }).val).1.spent

open Classical in
/-- What the counter `C` adds for a scanned occurrence: `C̄(q) d_e(q)` if it is canonical,
`C_e(w)` otherwise (chooseScale L9-L12). -/
noncomputable def scanCharge [Fintype T] [Fintype N] [DecidableEq T] [DecidableEq N]
    (G : CNFGrammar T N) (n nr : ℕ) (A : N) (ℓ : ℕ) (o : Occ T N) : ℕ :=
  if Canonical G A ℓ o.e o.word then cbar G A ℓ * dLen ℓ o.e else testCost G n nr A ℓ o

/-- The bucket scan (chooseScale L7-L14): buckets `j = 0, …, j_max` in order, bucket `j`
adding `bucket j` to the counter; as soon as `C > limit`, return the last fully completed
index (initially `0`); otherwise `j_max`.  Stopping in the middle of a bucket changes only
the cost, not the returned index. -/
def scanScale (jmax limit : ℕ) (bucket : ℕ → ℕ) : ℕ :=
  ((List.range (jmax + 1)).foldl (fun (x : ℕ × ℕ × Bool) j =>
      if x.2.2 then x else
        let C := x.2.1 + bucket j
        if limit < C then (x.1, C, true) else (j, C, false)) (0, 0, false)).1

/-- **`chooseScale(q, r)`** at the internal state `q = (A, [α+1, α+ℓ])`, returning the grid
index `j` of the scale `t_j`: draw the first retained stage `J` of every available
occurrence (L3-L6), bucket by `J`, then scan with limit `4 κ_ℓ C̄(q)` (L7-L14). -/
noncomputable def chooseScale [Fintype T] [Fintype N] [DecidableEq T] [DecidableEq N]
    (G : CNFGrammar T N) (n nr : ℕ) (smp : Samples T N) (A : N) (α ℓ : ℕ) : PMF ℕ := do
  let occ := occurrences G smp A α ℓ
  let J ← drawEach occ (fun o => firstStage (stageCap T n ℓ o)) 0
  let limit := 4 * kappa n ℓ * cbar G A ℓ
  pure (scanScale (jmax T ℓ) limit fun j =>
    ∑ o ∈ occ.filter (fun o => J o = j), scanCharge G n nr A ℓ o)

/-! ## `sample` -/

/-- `sample(q, t, r)` at a terminal state `q = (A, [α+1, α+1])` with `t = κ₁/|L(q)|`: each
`w ∈ L(q)` is stored independently with probability `roundDown(t) = 2^{-terminalExp}`. -/
noncomputable def terminalSample [Fintype T] [DecidableEq T] [DecidableEq N]
    (G : CNFGrammar T N) (n : ℕ) (A : N) : PMF (Sample T) := do
  let e := terminalExp G n A
  let kept ← keepEach (lang G A 1) fun _ => allZeros e
  pure (kept.image fun w => (w, e))

open Classical in
/-- `sample(q, t_j, r)` at an internal state (Lines `ln:sample-rate`, `ln:sample-retain`,
`ln:sample-filter`): retain every available occurrence independently with fresh bits,
with probability `a/(p₁p₂)`; store the word of each retained *canonical* occurrence with
rate `a`. -/
noncomputable def sampleInternal [Fintype T] [DecidableEq T] [DecidableEq N]
    (G : CNFGrammar T N) (n : ℕ) (smp : Samples T N) (A : N) (α ℓ j : ℕ) :
    PMF (Sample T) := do
  let occ := occurrences G smp A α ℓ
  let kept ← keepEach occ fun o => allZeros (retainExp T n ℓ o j)
  pure ((kept.filter fun o => Canonical G A ℓ o.e o.word).image fun o =>
    (o.word, storeExp T n ℓ o j))

/-- The core steps `ln:core-scale` and `ln:core-stored` at one productive state: the scale, then the stored sample. -/
noncomputable def sampleState [Fintype T] [Fintype N] [DecidableEq T] [DecidableEq N]
    (G : CNFGrammar T N) (n nr : ℕ) (smp : Samples T N) (A : N) (α ℓ : ℕ) : PMF (Sample T) :=
  if ℓ = 1 then terminalSample G n A
  else do
    let j ← chooseScale G n nr smp A α ℓ
    sampleInternal G n smp A α ℓ j

/-! ## The core and the algorithm -/

/-- One repetition of `countCFGcore` (`ln:core-order` through `ln:core-stored`): productive states bottom-up by length
`ℓ = 1, …, n`, then by start `α`, then by head. -/
noncomputable def repetition [Fintype T] [Fintype N] [DecidableEq T] [DecidableEq N]
    (G : CNFGrammar T N) (n nr : ℕ) : PMF (Samples T N) :=
  (List.range' 1 n).foldlM (fun smp ℓ =>
      (List.range (n + 1 - ℓ)).foldlM (fun smp α =>
          (productiveHeads G ℓ).foldlM (fun smp A => do
              let s ← sampleState G n nr smp A α ℓ
              pure fun B a m => if B = A ∧ a = α ∧ m = ℓ then s else smp B a m)
            smp)
        smp)
    fun _ _ _ => ∅

/-- `Y_r(q_*) = Σ_{w ∈ S_r(q_*)} 1/p_r(w, q_*)` (`ln:core-count`), `q_* = (S, [1, n])`. -/
def rootCount (G : CNFGrammar T N) (n : ℕ) (smp : Samples T N) : ℕ :=
  ∑ p ∈ smp G.start 0 n, 2 ^ p.2

/-- The `countCFGcore` algorithm **without the operation limit**: the numerator
`Σ_r Y_r(q_*)` of the core output over the denominator `n_r`, from `n_r` independent
repetitions.  (The limit is not expressible here; see the module docstring.) -/
noncomputable def coreSum [Fintype T] [Fintype N] [DecidableEq T] [DecidableEq N]
    (G : CNFGrammar T N) (n nr : ℕ) : PMF ℕ :=
  (List.range nr).foldlM (fun acc _ => do
      let smp ← repetition G n nr
      pure (acc + rootCount G n smp)) 0

/-- The law of the numerator of one **bounded** core (`countCFGcore` with limit `θ`,
returning `0` when interrupted), read from the program: core `0` of `Program.core` on the
tape of fair bits of one core.  The only program-side law in this file. -/
noncomputable def boundedCore [Fintype T] [Fintype N] [DecidableEq T] [DecidableEq N]
    (G : CNFGrammar T N) (n nr : ℕ) : PMF ℕ :=
  (Run.tape 1 (Program.coreLimit G.size n nr)).map fun c =>
    Interface.coreNum (Interface.tables G n nr) c 0 nr G.start

/-- `median(x₁, …, x_k)`: the `⌈k/2⌉`-th smallest input,
i.e. sorted index `(k+1)/2 − 1`. -/
def median (xs : List ℚ) : ℚ :=
  (xs.mergeSort fun a b => decide (a ≤ b)).getD ((xs.length + 1) / 2 - 1) 0

/-- **`countCFG`** (Algorithm `alg:counter-new`) with `n_r = nr`, `n_s = ns`, and the law
`core` of one core's output numerator (over `n_r`): if `E(S, n) = 0` return `0`; else
run `n_s` independent cores and return the median of their outputs. -/
noncomputable def countCFG [Fintype T] [DecidableEq T] [DecidableEq N] (G : CNFGrammar T N)
    (n nr ns : ℕ) (core : PMF ℕ) : PMF ℚ :=
  if productive G G.start n then do
    let nums ← (List.range ns).mapM fun _ => core
    pure (median (nums.map fun x => (x : ℚ) / (nr : ℚ)))
  else pure 0

/-- The law of `est` for `countCFG(G, n, ε, δ)`: `n_r = ⌈ε⁻²⌉`, `n_s = ⌈log₂ δ⁻¹⌉`, and
the bounded cores of the program.  The bridge target is
`(Run.cfgLaw G n ε δ).map Charged.val = countCFGLaw G n ε δ`. -/
noncomputable def countCFGLaw [Fintype T] [Fintype N] [DecidableEq T] [DecidableEq N]
    (G : CNFGrammar T N) (n : ℕ) (ε δ : ℝ) : PMF ℚ :=
  countCFG G n (Run.repetitions ε) (Run.cores δ) (boundedCore G n (Run.repetitions ε))

end

end CFG.Pseudocode

/-! ## Samples and chart entries in paper coordinates

The interval correspondence in `Interface/Encoding.lean` identifies the entries
read by the root count, child sample lookups, and substring chart.
-/

namespace CFG.Interface.PaperInterval

variable {n : ℕ} {T N : Type}

/-- Look up the sample for the paper's state `(A,I)`. -/
def sampleAt (I : PaperInterval n) (smp : Pseudocode.Samples T N) (A : N) :
    Pseudocode.Sample T := smp A I.offset I.length

/-- The root count uses the sample for `(S,[1,n])`. -/
theorem rootCount_eq (G : CNFGrammar T N) (hn : 1 ≤ n) (smp : Pseudocode.Samples T N) :
    Pseudocode.rootCount G n smp = ∑ p ∈ (root n hn).sampleAt smp G.start, 2 ^ p.2 := by
  rw [Pseudocode.rootCount, sampleAt, (root_coordinates hn).1, (root_coordinates hn).2]

/-- An available occurrence at `(A,I)` uses precisely the two child samples
selected by its decomposition in the paper. -/
theorem mem_occurrences_iff [Fintype T] [DecidableEq T] [DecidableEq N]
    (G : CNFGrammar T N) (smp : Pseudocode.Samples T N) (A : N) (I : PaperInterval n)
    (o : Pseudocode.Occ T N) (hk : 1 ≤ o.e.k) (hlt : o.e.k < I.length) :
    o ∈ Pseudocode.occurrences G smp A I.offset I.length ↔
      o.e ∈ Pseudocode.decomps G A I.length ∧
      (o.w1, o.e1) ∈ (I.leftChild o.e.k hk hlt).sampleAt smp o.e.left ∧
      (o.w2, o.e2) ∈ (I.rightChild o.e.k hlt).sampleAt smp o.e.right := by
  obtain ⟨ha, hℓ, hb, hm⟩ := I.split_coordinates hk hlt
  simp only [sampleAt, ha, hℓ, hb, hm, Pseudocode.occurrences, Finset.mem_biUnion,
    List.mem_toFinset, Finset.mem_image, Finset.mem_product]
  constructor
  · rintro ⟨e, he, ⟨⟨u, eu⟩, ⟨v, ev⟩⟩, ⟨hu, hv⟩, rfl⟩
    exact ⟨he, hu, hv⟩
  · rintro ⟨he, hu, hv⟩
    exact ⟨o.e, he, ((o.w1, o.e1), (o.w2, o.e2)), ⟨hu, hv⟩, rfl⟩

/-- The chart bit records derivability of the substring at the absolute coordinates
of its cell. The stored word starts at `I.offset`. -/
theorem trueChart_cell_iff [DecidableEq T] [DecidableEq N] (G : CNFGrammar T N)
    (I : PaperInterval n) (w : List T) (hw : w.length = I.length) (A : N)
    (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ I.length) :
    Pseudocode.trueChart G w A i j = true ↔
      let cell := I.chartCell i j hi hij hj
      Pseudocode.Derives G A ((w.drop (cell.offset - I.offset)).take cell.length) := by
  dsimp only
  have hα := I.first_pos
  have start : (I.chartCell i j hi hij hj).offset - I.offset = i - 1 := by
    dsimp [chartCell, offset]
    omega
  have size : (I.chartCell i j hi hij hj).length = j + 1 - i := by
    dsimp [chartCell, length]
    omega
  simp [Pseudocode.trueChart, hi, hij, hw, hj, start, size]

end CFG.Interface.PaperInterval
