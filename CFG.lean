/-
# CFG

Root module. Importing `CFG` must pull in the headline theorem, so that
`import CFG` and a bare `lake build` both compile *and expose* the result.

Keep this file a pure aggregation of area roots — put content in the modules.
-/

import CFG.Model.Theorem
import CFG.Analysis.FreshWork
import CFG.Analysis.MembershipCosts
import CFG.Analysis.Mutation
import CFG.Analysis.SecondMomentRecursion
import CFG.Analysis.StateMoments
import CFG.Analysis.UnbiasedAtoms

/-
The whole-development checks. Imported here and nowhere else, because a file
nothing imports is a file `lake build` never compiles — and a check that never
runs is worse than no check, since it will be believed.
-/
import CFG.Meta.Audit
