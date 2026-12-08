module

public import ORRW.Support.PathExitTime
public import ORRW.Frozen.AlmostSure.DisplacementAlmostSure

@[expose] public section

/-!
# Displacement and exit times

The three assertions of Proposition 6.1 hold with one dimension-dependent
constant. The fixed-time expectation is taken over finite histories; the
almost-sure liminf is taken over the infinite path law, in `EReal`.
-/

open MeasureTheory Filter
open scoped ENNReal

namespace ORRW

/-- The exit-time, expected displacement, and almost-sure displacement bounds
with a common dimension-dependent constant. -/
theorem displacement_and_exit_time (d : ℕ) (hd : 2 ≤ d) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (β : ℝ) (hβ : 1 ≤ β),
      (∀ r : ℕ,
        ∫⁻ ω, (boxExitTime r ω : ℝ≥0∞)
          ∂(@pathMeasure d ⟨(by decide : 0 < 2).trans_le hd⟩ β ⟨hβ⟩) ≤
          ENNReal.ofReal (C * β * (2 * (r : ℝ) + 1) ^ (d + 1))) ∧
      (∀ n : ℕ,
        C⁻¹ * β ^ (-((1 : ℝ) / ((d : ℝ) + 1))) *
            (n : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) ≤
          expect (d := d) n β
            (fun w => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
              (fun k => ‖pos w k‖))) ∧
      (∀ᵐ ω ∂(@pathMeasure d ⟨(by decide : 0 < 2).trans_le hd⟩ β ⟨hβ⟩),
        ((C⁻¹ * β ^ (-((1 : ℝ) / ((d : ℝ) + 1))) : ℝ) : EReal) ≤
          Filter.liminf (fun n : ℕ =>
            (((n : ℝ) ^ (-((1 : ℝ) / ((d : ℝ) + 1))) *
              (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
                (fun k => ‖pos (ofPath n ω) k‖) : ℝ) : EReal)) atTop) := by
  let : Fact (0 < d) := ⟨(by decide : 0 < 2).trans_le hd⟩
  obtain ⟨C₀, hC₀, hexit⟩ := lintegral_boxExitTime_le hd
  obtain ⟨c₁, C₁, hc₁, _, hdisp⟩ := Support.displacement_of hd
  obtain ⟨c₂, hc₂, hae⟩ := Frozen.displacement_ae hd
  let C := max C₀ (max c₁⁻¹ c₂⁻¹)
  have hC₀C : C₀ ≤ C := le_max_left _ _
  have hC : 1 ≤ C := hC₀.trans hC₀C
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hc₁C : C⁻¹ ≤ c₁ := by
    have h := inv_le_inv₀ hCpos (inv_pos.mpr hc₁) |>.2
      ((le_max_left c₁⁻¹ c₂⁻¹).trans (le_max_right C₀ _))
    simpa only [inv_inv] using h
  have hc₂C : C⁻¹ ≤ c₂ := by
    have h := inv_le_inv₀ hCpos (inv_pos.mpr hc₂) |>.2
      ((le_max_right c₁⁻¹ c₂⁻¹).trans (le_max_right C₀ _))
    simpa only [inv_inv] using h
  refine ⟨C, hC, fun β hβ => ⟨?_, ?_, ?_⟩⟩
  · intro r
    refine (hexit β hβ r).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC₀C (zero_le_one.trans hβ)) (by positivity)
  · intro n
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc₁C
      (Real.rpow_nonneg (zero_le_one.trans hβ) _))
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans ((hdisp β hβ).2 n)
  · filter_upwards [hae β hβ] with ω hω
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hω, Filter.eventually_gt_atTop 0] with n hn hnpos
    apply EReal.coe_le_coe
    have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
    have hpow : 0 < (n : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)) :=
      Real.rpow_pos_of_pos hnR _
    have hb : 0 ≤ β ^ (-((1 : ℝ) / ((d : ℝ) + 1))) :=
      Real.rpow_nonneg (zero_le_one.trans hβ) _
    have hbound := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc₂C hb)
      hpow.le).trans hn
    rw [Real.rpow_neg hnR.le]
    rw [mul_comm ((n : ℝ) ^ ((1 : ℝ) / ((d : ℝ) + 1)))⁻¹]
    exact (le_mul_inv_iff₀ hpow).2 hbound

end ORRW
