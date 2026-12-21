import Proofs.BudgetedFiniteNImpossibility
import Proofs.HeavyTailLevel2Bridge
import Proofs.SublinearBanditKinkBound
import Proofs.EndogenousKyleNashEquilibrium
import Proofs.OpenBoundariesClosure
import Proofs.InternalNettingCurvatureExact
import Proofs.Formal.MF_NettingAtom
import Proofs.Formal.MF_SmoothClarke
import Proofs.Formal.MF_H1Breach
import Proofs.Formal.MF_Attribution
import Proofs.Formal.MF_NonLocalAndAudit

namespace MachineMarkets

/-!
# CompanionSuite (v62)
Consolidates the 5 zero-dependency companion modules (Theorems 2.22, 3.11, 4.2, 4.3,
and OpenBoundariesClosure / InternalNettingCurvatureExact) together with the
zero-Mathlib Formal/MF_* cores.
-/

theorem companion_suite_consistency :
    cMax 1 1 = 2 ∧
    studentTVar 6 = 3 / 2 ∧
    banditExposureBound 2 10 (3/10) (1/10) 2000 < epsGreedyExposure (1/10) 1 ∧
    kyleClearedEq 1 (1/2) 1 (4/3) 1 = 0 ∧
    partialKinkOvershoot (9/10000) 1 0 1 (7/10) = 81 / 1000000 := by
  refine ⟨worked_example_cmax, t6_variance_exact, bandit_rational_witness.2.2.1,
          smooth_fee_kyle_rational_eq.1, thmS114_partial_kink_witness⟩

end MachineMarkets
