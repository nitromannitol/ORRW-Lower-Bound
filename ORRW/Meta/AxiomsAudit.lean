import ORRW.MainTheorems
import ORRW.Support.Electrical
import ORRW.Support.CesaroSharp
import ORRW.Support.PathExitTime
import ORRW.Support.PathSupermartingale
import ORRW.Support.PathTimeCharge
import ORRW.Support.DisplacementLiminf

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
of Lemma 4.1 are also included.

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
