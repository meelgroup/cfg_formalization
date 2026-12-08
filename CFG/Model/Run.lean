import CFG.Model.Program
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Run: the law of one run of `countCFG(G, n, ε, δ)`

The paper's only randomness is a sequence of independent fair bits.
The program reads them from a sealed family
`coins : Coins (ℕ × ℕ)`, core `i` reading `(i, 0), (i, 1), …` in order.  This file puts
the law of independent fair bits on that family and pushes it through the program.

* **The tape.**  Each position `(i, k)` of the window `i < n_s`, `k < θ` is
  independently "heads" (the bit is `1`) with probability `1/2` (`fairBit`, the uniform
  `PMF` on `Bool`), folded over the window in a fixed order (`heads`).  Positions
  outside the window are never heads.  The window is wide enough: a core is charged at
  most `θ` operations and each bit trial is a separate block of 16 charged operations,
  so core `i` reads fewer than `θ` bits, and only cores `i < n_s` run.  That the
  program reads no position outside the window — so that this finite tape is the
  paper's infinite sequence of fair bits as far as the run can tell — is the
  interpretation obligation `countCFG_tape_window` stated in `Model/Theorem.lean`.
* **The run.**  `cfgLaw G n ε δ : PMF (Charged Op Cell ℚ)` is the law of the charged
  run: `Charged.val` of an outcome is the estimate `est`, `Charged.steps rate` of the
  *same* outcome is its word-operation count.  Both claims of the theorem are operators
  applied to this one law (arlib's `ChargedPMF` design).
* **Parameters.**  `n_r = ⌈ε⁻²⌉` and `n_s = ⌈log₂ δ⁻¹⌉` are computed here from the real
  inputs and handed to the program as integers, uncharged — the paper's convention
  "supply the integers `n_r = ⌈ε⁻²⌉` and `n_s = ⌈log₂(δ⁻¹)⌉`".
  `n_s` uses `Real.logb 2 δ⁻¹`, not
  `⌊δ⁻¹⌋`.

No probability-specific fact is assumed here; the law is a pushforward of fair bits,
normalised by construction.
-/

namespace CFG.Run

open Arlib.Computation (Charged Coins)
open CFG.Model.Operations
open scoped ENNReal

/-- `n_r = ⌈ε⁻²⌉`, the number of repetitions per core (Line 3). -/
noncomputable def repetitions (ε : ℝ) : ℕ := ⌈(ε ^ 2)⁻¹⌉₊

/-- `n_s = ⌈log₂(δ⁻¹)⌉`, the number of cores (Line 3). -/
noncomputable def cores (δ : ℝ) : ℕ := ⌈Real.logb 2 δ⁻¹⌉₊

/-- The bit positions a run of `n_s = ns` cores with limit `θ = B` may read:
`(i, k)` with `i < ns`, `k < B`, in a fixed order. -/
def window (ns B : ℕ) : List (ℕ × ℕ) :=
  (List.range ns).flatMap fun i => (List.range B).map fun k => (i, k)

/-- One fair bit: `true` (the bit is `1`) and `false` each with probability `1/2`. -/
noncomputable def fairBit : PMF Bool :=
  PMF.ofFintype (fun _ => (2 : ℝ≥0∞)⁻¹) (by simp [ENNReal.mul_inv_cancel])

/-- The positions whose bit is `1`: every window position independently with
probability `1/2`, no position outside the window. -/
noncomputable def heads (ns B : ℕ) : PMF (Finset (ℕ × ℕ)) :=
  (window ns B).foldlM (fun (s : Finset (ℕ × ℕ)) (idx : ℕ × ℕ) => do
      let b ← fairBit
      pure (if b then insert idx s else s)) ∅

/-- The tape of fair bits, as the sealed family the program reads. -/
noncomputable def tape (ns B : ℕ) : PMF (Coins (ℕ × ℕ)) :=
  (heads ns B).map Coins.ofFinset

/-- **The law of one run of `countCFG(G, n, ε, δ)`**: the charged program
`Program.countCFG G n n_r n_s` applied to the tape of fair bits, with `n_r = ⌈ε⁻²⌉`,
`n_s = ⌈log₂ δ⁻¹⌉`, and the window of `n_s` cores × `θ = 2^29 g² n⁵ n_r` bits. -/
noncomputable def cfgLaw {T N : Type} [Fintype T] [Fintype N] [DecidableEq T] [DecidableEq N]
    (G : CNFGrammar T N) (n : ℕ) (ε δ : ℝ) : PMF (Charged Op Cell ℚ) :=
  (tape (cores δ) (Program.coreLimit G.size n (repetitions ε))).map
    (Program.countCFG G n (repetitions ε) (cores δ))

end CFG.Run

#modelClosure CFG.Run.cfgLaw
#modelClosure CFG.Run.tape
#modelClosure CFG.Run.repetitions
#modelClosure CFG.Run.cores
