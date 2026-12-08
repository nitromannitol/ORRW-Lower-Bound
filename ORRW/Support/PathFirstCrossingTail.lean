module

public import ORRW.Support.PathFirstCrossing
public import ORRW.Frozen.Tail.SigmaTail

@[expose] public section

/-!
# Tail of the first crossing time

The first crossing time on the infinite path satisfies the stretched-exponential
upper tail bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory

namespace ORRW

private theorem threshold_lt_map_iff (a : ℝ) (ha : 0 ≤ a) (t : WithTop ℕ) :
    (a : WithTop ℝ) < WithTop.map (fun n : ℕ => (n : ℝ)) t ↔
      (⌊a⌋₊ : WithTop ℕ) < t := by
  induction t using WithTop.recTopCoe with
  | top => simp
  | coe n =>
    change ((a : WithTop ℝ) < ((n : ℝ) : WithTop ℝ)) ↔
      ((⌊a⌋₊ : WithTop ℕ) < (n : WithTop ℕ))
    rw [WithTop.coe_lt_coe]
    change a < (n : ℝ) ↔ (⌊a⌋₊ : ℕ∞) < (n : ℕ∞)
    rw [ENat.natCast_lt_natCast]
    simpa only [not_le] using (not_congr (Nat.le_floor_iff (n := n) ha)).symm

/-- The first crossing time has a stretched-exponential tail under the path law. -/
theorem pathSigma_tail (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (β : ℝ) (hβ : 1 ≤ β), ∀ k : ℕ, 1 ≤ k →
      (@pathMeasure d ⟨by omega⟩ β ⟨hβ⟩)
          {ω | ((8 * C * β * (k : ℝ) ^ (1 + (1 : ℝ) / (d : ℝ)) : ℝ) : WithTop ℝ) <
            WithTop.map (fun n : ℕ => (n : ℝ)) (pathSigma k ω)} ≤
        ENNReal.ofReal (Real.exp (-(C⁻¹ * (k : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ))))) := by
  classical
  have hd0 : 0 < d := by omega
  obtain ⟨c, K, hc, hK, htail⟩ := Frozen.sigma_tail d hd
  let C : ℝ := max (max 1 K) c⁻¹
  have hC1 : 1 ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
  have hCK : K ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
  have hCc : c⁻¹ ≤ C := le_max_right _ _
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  have hCinv : C⁻¹ ≤ c := by
    have := inv_le_inv₀ hCpos (inv_pos.mpr hc) |>.2 hCc
    simpa using this
  refine ⟨C, hC1, ?_⟩
  intro β hβ k hk
  have : Fact (0 < d) := ⟨hd0⟩
  have : Fact (1 ≤ β) := ⟨hβ⟩
  let a : ℝ := 8 * C * β * (k : ℝ) ^ (1 + (1 : ℝ) / (d : ℝ))
  let b : ℝ := 8 * K * β * (k : ℝ) ^ (1 + (1 : ℝ) / (d : ℝ))
  let m : ℕ := ⌊a⌋₊
  let N : ℕ := ⌈a⌉₊
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hba : b ≤ a := by
    dsimp [a, b]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCK (by norm_num)) (by linarith)) (Real.rpow_nonneg (by positivity) _)
  have haN : a ≤ (N : ℝ) := Nat.le_ceil a
  have hmN : m ≤ N := by
    have h : (m : ℝ) ≤ (N : ℝ) := (Nat.floor_le ha).trans haN
    exact_mod_cast h
  have hevent :
      {ω : ℕ → Dir d | (a : WithTop ℝ) <
        WithTop.map (fun n : ℕ => (n : ℝ)) (pathSigma k ω)} =
      {ω | m < sigma (ofPath N ω) k} := by
    ext ω
    simp only [Set.mem_ofPred_eq, threshold_lt_map_iff a ha]
    change (m : WithTop ℕ) < pathSigma k ω ↔ m < sigma (ofPath N ω) k
    rw [lt_iff_not_ge, lt_iff_not_ge, pathSigma_le_iff,
      ← E_ofPath_eq_pathEdgeSet ω hmN, ← sigma_le_iff _ hmN]
  have hprob : prb (d := d) N β (fun w => m < sigma w k) ≤
      prb (d := d) N β (fun w => b < (sigma w k : ℝ)) := by
    apply Support.prb_mono hd0 hβ
    intro w hw
    have hfloor : a < (sigma w k : ℝ) := by
      have : ¬ sigma w k ≤ ⌊a⌋₊ := by simpa [m] using (not_le.mpr hw)
      exact lt_of_not_ge (fun h => this ((Nat.le_floor_iff ha).2 h))
    exact lt_of_le_of_lt hba hfloor
  have hexp : Real.exp (-(c * (k : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)))) ≤
      Real.exp (-(C⁻¹ * (k : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)))) := by
    apply Real.exp_le_exp.mpr
    have hp : 0 ≤ (k : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) := Real.rpow_nonneg (by positivity) _
    have := mul_le_mul_of_nonneg_right hCinv hp
    linarith
  change pathMeasure β {ω | (a : WithTop ℝ) <
      WithTop.map (fun n : ℕ => (n : ℝ)) (pathSigma k ω)} ≤ _
  rw [hevent, pathMeasure_event (β := β) N (fun w => m < sigma w k)]
  exact ENNReal.ofReal_le_ofReal (hprob.trans ((htail β hβ k hk N (hba.trans haN)).trans hexp))

end ORRW
