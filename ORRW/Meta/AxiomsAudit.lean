module

public import ORRW.MainTheorems
public import ORRW.Support.Electrical
public import ORRW.Support.CesaroSharp
public import ORRW.Support.PathCharge
public import ORRW.Support.PathExitTime
public import ORRW.Support.PathFirstCrossingTail
public import ORRW.Support.PathInsertionOrder
public import ORRW.Support.PathSupermartingale
public import ORRW.Support.PathTimeCharge
public import ORRW.Support.DisplacementLiminf

@[expose] public section

/-!
# Axioms audit

Building this module prints the axiom dependencies of the four main theorems
of `ORRW/MainTheorems.lean`.  Each must report exactly the three standard
foundational axioms of Mathlib: `propext`, `Classical.choice`, `Quot.sound`.

Nothing is assumed in this development: no theorem takes a cited result as a
hypothesis, and no `axiom` is declared.  `ORRW/Certificate.lean` prints the
axioms of all 24 registered statements. The electrical form of Lemma 2.2,
display `eq:cesaro`, the full exit-time bound, and the common-constant
form of Proposition 6.1 are reported below as well. The path supermartingale and
position-history filtration of Lemma 3.1 and the stopped exponential moment
of Lemma 5.1 are also included, along with the first-crossing stopping time,
Lemma 3.2, and Propositions 3.3 and 5.2 on the path law.

This file is not imported by the library root; the report runs when it is built
explicitly (`lake build ORRW.Meta.AxiomsAudit`), as continuous integration
does on every push.
-/

#print axioms ORRW.range_lower_bound
#print axioms ORRW.range_tail
#print axioms ORRW.range_ae
#print axioms ORRW.occupation_measure
#print axioms ORRW.Electrical.one_point_insertion_electrical
#print axioms ORRW.occupation_cesaro_sharp
#print axioms ORRW.lintegral_boxExitTime_le
#print axioms ORRW.displacement_and_exit_time
#print axioms ORRW.pos_ofPath_eq_pathPos
#print axioms ORRW.pathFiltration
#print axioms ORRW.pathFiltration_eq_comap_positions
#print axioms ORRW.prefixPotential
#print axioms ORRW.pathPotential
#print axioms ORRW.pathPotential_stronglyAdapted
#print axioms ORRW.pathMeasure_map_ofPath
#print axioms ORRW.integrable_comp_ofPath
#print axioms ORRW.prefixPotential_step_le
#print axioms ORRW.integral_comp_ofPath
#print axioms ORRW.pathPotential_setIntegral_succ_le
#print axioms ORRW.path_supermartingale
#print axioms ORRW.exists_eq_comp_ofPath
#print axioms ORRW.prefix_step_le_of_supermartingale
#print axioms ORRW.stoppedClock
#print axioms ORRW.coe_stoppedClock
#print axioms ORRW.path_time_versus_charge
#print axioms ORRW.pathSigma_isStoppingTime
#print axioms ORRW.pathEdgeSet_card_pathSigma
#print axioms ORRW.path_insertion_order
#print axioms ORRW.Gamma_ofPath_eq_pathCharge
#print axioms ORRW.pathCharge_succ
#print axioms ORRW.pathCharge_le_ae
#print axioms ORRW.pathSigma_tail
