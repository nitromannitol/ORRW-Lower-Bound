module

public import ORRW.Support.AlmostSure
public import ORRW.Support.Displacement

@[expose] public section

/-!
# Exit times on the infinite ORRW path space

Proposition 6.1 of Bou-Rabee and Peres takes the expectation of the first exit
time. The infinite path law identifies each survival probability with the
finite-word law, so the uniform truncated bound controls the full expectation.
-/

open MeasureTheory
open scoped ENNReal

namespace ORRW

variable {d : ℕ}

/-- The position after `n` steps on a path of directions. -/
def pathPos (n : ℕ) (ω : ℕ → Dir d) : Site d := pos (ofPath n ω) n

/-- Positions within a prefix agree with the positions on the infinite path. -/
theorem pos_ofPath_eq_pathPos (ω : ℕ → Dir d) {n j : ℕ} (hj : j ≤ n) :
    pos (ofPath n ω) j = pathPos j ω := by
  induction n with
  | zero =>
      obtain rfl := Nat.eq_zero_of_le_zero hj
      rfl
  | succ n ih =>
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · rfl
      · have hjn := Nat.le_of_lt_succ hj
        exact (LatticeProb.pos_init (ofPath (n + 1) ω) hjn).symm.trans (ih hjn)

open Classical in
/-- The first time the walk leaves the box of sup-norm radius `r`, with value `⊤` if it stays
in the box forever. -/
noncomputable def boxExitTime (r : ℕ) (ω : ℕ → Dir d) : ℕ∞ :=
  if h : ∃ n, (r : ℝ) < ‖pathPos n ω‖ then (Nat.find h : ℕ∞) else ⊤

private theorem lt_boxExitTime_iff (r m : ℕ) (ω : ℕ → Dir d) :
    (m : ℕ∞) < boxExitTime r ω ↔ ∀ j ≤ m, ‖pathPos j ω‖ ≤ (r : ℝ) := by
  classical
  unfold boxExitTime
  split
  next h =>
    rw [ENat.natCast_lt_natCast]
    constructor
    · intro hlt j hj
      exact le_of_not_gt fun hout => (not_le_of_gt hlt) ((Nat.find_min' h hout).trans hj)
    · intro hstay
      exact lt_of_not_ge fun hle => (not_lt_of_ge (hstay _ hle)) (Nat.find_spec h)
  next h =>
    constructor
    · intro _ j _
      exact le_of_not_gt fun hout => h ⟨j, hout⟩
    · intro _
      exact ENat.natCast_lt_top m

private theorem boxSurvival_eq_prefix (r : ℕ) {m N : ℕ} (hm : m ≤ N) :
    {ω : ℕ → Dir d | (m : ℕ∞) < boxExitTime r ω} =
      {ω : ℕ → Dir d | ∀ j ≤ m, ‖pos (ofPath N ω) j‖ ≤ (r : ℝ)} := by
  ext ω
  simp only [Set.mem_ofPred_eq, lt_boxExitTime_iff]
  constructor
  · intro h j hj
    rw [pos_ofPath_eq_pathPos ω (hj.trans hm)]
    exact h j hj
  · intro h j hj
    exact pos_ofPath_eq_pathPos ω (hj.trans hm) ▸ h j hj

private theorem measurableSet_boxSurvival (r m : ℕ) :
    MeasurableSet {ω : ℕ → Dir d | (m : ℕ∞) < boxExitTime r ω} := by
  rw [boxSurvival_eq_prefix r (le_refl m)]
  have h : MeasurableSet {w : Fin m → Dir d | ∀ j ≤ m, ‖pos w j‖ ≤ (r : ℝ)} :=
    (Set.to_countable _).measurableSet
  exact h.preimage (measurable_ofPath m)

private theorem toENNReal_eq_tsum_lt (t : ℕ∞) :
    (t : ℝ≥0∞) = ∑' m : ℕ, if (m : ℕ∞) < t then 1 else 0 := by
  cases t with
  | top => simp
  | coe n =>
      simp only [ENat.toENNReal_coe, ENat.natCast_lt_natCast]
      rw [tsum_eq_sum (s := Finset.range n)]
      · rw [Finset.sum_congr rfl (fun m hm => ite_eq_left (Finset.mem_range.mp hm))]
        simp
      · intro m hm
        exact ite_eq_right (fun h => hm (Finset.mem_range.mpr h))

/-- The untruncated expected exit time in Proposition 6.1. -/
theorem lintegral_boxExitTime_le (hd : 2 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (β : ℝ) (hβ : 1 ≤ β) (r : ℕ),
      ∫⁻ ω, (boxExitTime r ω : ℝ≥0∞)
        ∂(@pathMeasure d ⟨(by decide : 0 < 2).trans_le hd⟩ β ⟨hβ⟩) ≤
        ENNReal.ofReal (C * β * (2 * (r : ℝ) + 1) ^ (d + 1)) := by
  classical
  obtain ⟨C, _, hbound⟩ := Support.exit_time_bound hd
  refine ⟨max C 1, le_max_right _ _, fun β hβ r => ?_⟩
  let : Fact (0 < d) := ⟨(by decide : 0 < 2).trans_le hd⟩
  let : Fact (1 ≤ β) := ⟨hβ⟩
  let S (m : ℕ) := {ω : ℕ → Dir d | (m : ℕ∞) < boxExitTime r ω}
  have hS (m : ℕ) : MeasurableSet (S m) := measurableSet_boxSurvival r m
  have htail (ω : ℕ → Dir d) :
      (boxExitTime r ω : ℝ≥0∞) = ∑' m : ℕ, (S m).indicator (fun _ => 1) ω := by
    rw [toENNReal_eq_tsum_lt]
    exact tsum_congr fun m => by
      by_cases h : (m : ℕ∞) < boxExitTime r ω <;> simp [S, h]
  calc
    ∫⁻ ω, (boxExitTime r ω : ℝ≥0∞) ∂pathMeasure β =
        ∑' m : ℕ, pathMeasure β (S m) := by
      simp_rw [htail, lintegral_tsum (fun m => (measurable_const.indicator (hS m)).aemeasurable)]
      exact tsum_congr (fun m => lintegral_indicator_one (hS m))
    _ ≤ ENNReal.ofReal (max C 1 * β * (2 * (r : ℝ) + 1) ^ (d + 1)) := by
      rw [ENNReal.tsum_eq_iSup_nat]
      refine iSup_le fun N => ?_
      calc
        ∑ m ∈ Finset.range N, pathMeasure β (S m) =
            ENNReal.ofReal (∑ m ∈ Finset.range N,
              prb (d := d) N β (fun w => ∀ j ≤ m, ‖pos w j‖ ≤ (r : ℝ))) := by
          rw [ENNReal.ofReal_sum_of_nonneg
            (fun _ _ => prb_nonneg (Fact.out : 0 < d) hβ N _)]
          exact Finset.sum_congr rfl fun m hm => by
            rw [show S m = _ from boxSurvival_eq_prefix r
              (Nat.le_of_lt (Finset.mem_range.mp hm))]
            exact pathMeasure_event (d := d) (β := β) N
              (fun w => ∀ j ≤ m, ‖pos w j‖ ≤ (r : ℝ))
        _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ((hbound β hβ r N).trans ?_)
          have hβ0 : 0 ≤ β := zero_le_one.trans hβ
          have hr0 : 0 ≤ 2 * (r : ℝ) + 1 := by positivity
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left C 1) hβ0) (pow_nonneg hr0 _)

end ORRW
