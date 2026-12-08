module

public import ORRW.Support.PathPrefixBridge
public import ORRW.Frozen.Tail.TimeVersusCharge

@[expose] public section

/-!
# Exponential moments at a path stopping time

The stopped clock, potential and charge are functions of the finite path
prefix. The finite-word exponential-moment bound then applies to the stopped
process on the canonical path law.
-/

open MeasureTheory
open scoped ENNReal BigOperators

namespace ORRW

variable {d : ℕ}

/-- The elapsed time truncated at a stopping time, allowing that time to be infinite. -/
noncomputable def stoppedClock (ζ : (ℕ → Dir d) → WithTop ℕ) : ℕ → (ℕ → Dir d) → ℕ :=
  stoppedProcess (fun n _ => n) ζ

/-- The finite stopped clock is exactly the minimum of the horizon and the stopping time. -/
theorem coe_stoppedClock (ζ : (ℕ → Dir d) → WithTop ℕ) (n : ℕ) (ω : ℕ → Dir d) :
    (stoppedClock ζ n ω : WithTop ℕ) = min (n : WithTop ℕ) (ζ ω) := by
  have hf : min (n : WithTop ℕ) (ζ ω) ≠ ⊤ :=
    (lt_of_le_of_lt (min_le_left _ _) (WithTop.coe_lt_top n)).ne
  change ((min (n : WithTop ℕ) (ζ ω)).untopA : WithTop ℕ) = min (n : WithTop ℕ) (ζ ω)
  rw [WithTop.untopA_eq_untop hf]
  exact WithTop.coe_untop _ hf

private def clockStep (ζ : (ℕ → Dir d) → WithTop ℕ) (n : ℕ) (ω : ℕ → Dir d) : ℕ :=
  if (n : WithTop ℕ) < ζ ω then 1 else 0

private theorem stoppedClock_zero (ζ : (ℕ → Dir d) → WithTop ℕ) (ω : ℕ → Dir d) :
    stoppedClock ζ 0 ω = 0 := by
  have hz : ((0 : ℕ) : WithTop ℕ) ≤ ζ ω := bot_le
  exact stoppedProcess_eq_of_le hz

private theorem stoppedClock_succ (ζ : (ℕ → Dir d) → WithTop ℕ) (n : ℕ) (ω : ℕ → Dir d) :
    stoppedClock ζ (n + 1) ω = stoppedClock ζ n ω + clockStep ζ n ω := by
  by_cases h : (n : WithTop ℕ) < ζ ω
  · have hs : ((n + 1 : ℕ) : WithTop ℕ) ≤ ζ ω := by
      change ((n + 1 : ℕ) : ℕ∞) ≤ (ζ ω : ℕ∞)
      rw [Nat.cast_add, Nat.cast_one]
      exact ENat.natCast_add_one_le_iff.mpr h
    have hc : stoppedClock ζ n ω = n := stoppedProcess_eq_of_le h.le
    have hc' : stoppedClock ζ (n + 1) ω = n + 1 := stoppedProcess_eq_of_le hs
    simp only [clockStep, hc, hc', ite_eq_left h]
  · have hz : ζ ω ≤ (n : WithTop ℕ) := le_of_not_gt h
    have hs : ζ ω ≤ ((n + 1 : ℕ) : WithTop ℕ) :=
      hz.trans (WithTop.coe_le_coe.mpr (Nat.le_succ n))
    have hc : stoppedClock ζ n ω = (ζ ω).untopA := stoppedProcess_eq_of_ge hz
    have hc' : stoppedClock ζ (n + 1) ω = (ζ ω).untopA := stoppedProcess_eq_of_ge hs
    simp only [clockStep, hc, hc', ite_eq_right h, Nat.add_zero]

private theorem stronglyAdapted_stoppedClock {ζ : (ℕ → Dir d) → WithTop ℕ}
    (hζ : IsStoppingTime (pathFiltration d) ζ) : StronglyAdapted (pathFiltration d) (stoppedClock ζ) :=
  (show StronglyAdapted (pathFiltration d) (fun n _ => n) from fun _ => stronglyMeasurable_const)
    |>.stoppedProcess_of_discrete hζ

private theorem measurable_clockStep {ζ : (ℕ → Dir d) → WithTop ℕ}
    (hζ : IsStoppingTime (pathFiltration d) ζ) (n : ℕ) :
    Measurable[pathFiltration d n] (clockStep ζ n) :=
  Measurable.ite (hζ.measurableSet_gt n) measurable_const measurable_const

private theorem forall_word_of_ae_ofPath [Fact (0 < d)] {β : ℝ} [Fact (1 ≤ β)]
    (n : ℕ) (P : (Fin n → Dir d) → Prop)
    (h : ∀ᵐ ω ∂(pathMeasure β), P (ofPath n ω)) (v : Fin n → Dir d) : P v := by
  by_contra hv
  have hsub : {ω | ofPath n ω = v} ⊆ {ω | ¬ P (ofPath n ω)} := by
    intro ω hω hp
    exact hv (hω ▸ hp)
  have hb := measure_mono (μ := pathMeasure β) hsub
  rw [pathMeasure_ofPath, ae_iff.mp h] at hb
  exact (not_le_of_gt (ENNReal.ofReal_pos.mpr (prob_pos (Fact.out : 0 < d) (Fact.out : 1 ≤ β) v))) hb

private theorem stopped_at_zero {α : Type*} (u : ℕ → (ℕ → Dir d) → α)
    (ζ : (ℕ → Dir d) → WithTop ℕ) (ω : ℕ → Dir d) : stoppedProcess u ζ 0 ω = u 0 ω :=
  stoppedProcess_eq_of_le (show ((0 : ℕ) : WithTop ℕ) ≤ ζ ω from bot_le)

/-- The exponential-moment and tail bounds of Lemma 5.1 on the canonical path law.
The process is stopped at the given stopping time, and the estimate applies at each
finite horizon, including on paths where the stopping time is infinite. -/
theorem path_time_versus_charge (hd : 1 ≤ d) {β : ℝ} (hβ : 1 ≤ β)
    (Φ Γ : ℕ → (ℕ → Dir d) → ℝ) (ζ : (ℕ → Dir d) → WithTop ℕ)
    (hΦadapt : StronglyAdapted (pathFiltration d) Φ)
    (hΓadapt : StronglyAdapted (pathFiltration d) Γ)
    (hζ : IsStoppingTime (pathFiltration d) ζ) (p q b : ℝ) :
    letI : Fact (0 < d) := ⟨hd⟩
    letI : Fact (1 ≤ β) := ⟨hβ⟩
    (∀ᵐ ω ∂(pathMeasure β), Φ 0 ω = 0) →
    (∀ᵐ ω ∂(pathMeasure β), Γ 0 ω = 0) →
    Supermartingale (stoppedProcess (fun (n : ℕ) ω => (n : ℝ) + Φ n ω - Γ n ω) ζ)
      (pathFiltration d) (pathMeasure β) →
    (∀ n, ∀ᵐ ω ∂(pathMeasure β), 0 ≤ stoppedProcess Φ ζ n ω ∧ stoppedProcess Φ ζ n ω ≤ p) →
    (∀ n, ∀ᵐ ω ∂(pathMeasure β),
      0 ≤ stoppedProcess Γ ζ (n + 1) ω - stoppedProcess Γ ζ n ω ∧
        stoppedProcess Γ ζ (n + 1) ω - stoppedProcess Γ ζ n ω ≤ q) →
    (∀ n, ∀ᵐ ω ∂(pathMeasure β), stoppedProcess Γ ζ n ω ≤ b) →
    let θ : ℝ := 1 / (4 * (1 + p + q))
    (∀ N : ℕ, ∫ ω, Real.exp (θ * (stoppedClock ζ N ω : ℝ) / 2) ∂(pathMeasure β)
      ≤ Real.exp (2 * θ * b)) ∧
    (∀ (N : ℕ) (s : ℝ), 0 ≤ s →
      (pathMeasure β) {ω | 4 * b + s ≤ (stoppedClock ζ N ω : ℝ)} ≤
        ENNReal.ofReal (Real.exp (-(θ * s / 2)))) := by
  classical
  let : Fact (0 < d) := ⟨hd⟩
  let : Fact (1 ≤ β) := ⟨hβ⟩
  intro hΦ0 hΓ0 hsuper hΦrange hΓincr hΓbound
  let θ : ℝ := 1 / (4 * (1 + p + q))
  choose F hF using fun n => exists_eq_comp_ofPath hd n (stoppedProcess Φ ζ n)
    ((hΦadapt.stoppedProcess_of_discrete hζ n).measurable)
  choose G hG using fun n => exists_eq_comp_ofPath hd n (stoppedProcess Γ ζ n)
    ((hΓadapt.stoppedProcess_of_discrete hζ n).measurable)
  choose Z hZ using fun n => exists_eq_comp_ofPath hd n (stoppedClock ζ n)
    ((stronglyAdapted_stoppedClock hζ n).measurable)
  choose X hX using fun n => exists_eq_comp_ofPath hd n (clockStep ζ n) (measurable_clockStep hζ n)
  have hZ0 : ∀ v, Z 0 v = 0 := by
    apply forall_word_of_ae_ofPath (β := β) 0
    exact Filter.Eventually.of_forall fun ω => (hZ 0 ω).symm.trans (stoppedClock_zero ζ ω)
  have hF0 : ∀ v, F 0 v = 0 := by
    apply forall_word_of_ae_ofPath (β := β) 0
    filter_upwards [hΦ0] with ω hω
    rw [← hF 0 ω, stopped_at_zero, hω]
  have hG0 : ∀ v, G 0 v = 0 := by
    apply forall_word_of_ae_ofPath (β := β) 0
    filter_upwards [hΓ0] with ω hω
    rw [← hG 0 ω, stopped_at_zero, hω]
  have hXle : ∀ n v, X n v ≤ 1 := by
    intro n
    apply forall_word_of_ae_ofPath (β := β) n
    exact Filter.Eventually.of_forall fun ω => by
      rw [← hX n ω]
      unfold clockStep
      split <;> decide
  have hZstep : ∀ n (v : Fin n → Dir d) (a : Dir d),
      Z (n + 1) (Fin.snoc v a) = Z n v + X n v := by
    intro n v a
    have hs := forall_word_of_ae_ofPath (β := β) (n + 1)
      (fun w => Z (n + 1) w = Z n (Fin.init w) + X n (Fin.init w))
      (Filter.Eventually.of_forall fun ω => by
        change Z (n + 1) (ofPath (n + 1) ω) = Z n (ofPath n ω) + X n (ofPath n ω)
        rw [← hZ, ← hZ, ← hX]
        exact stoppedClock_succ ζ n ω) (Fin.snoc v a)
    simpa only [Fin.init_snoc] using hs
  have hFrange : ∀ n v, 0 ≤ F n v ∧ F n v ≤ p := by
    intro n
    apply forall_word_of_ae_ofPath (β := β) n
    simpa only [← hF n] using hΦrange n
  have hGbound : ∀ n v, G n v ≤ b := by
    intro n
    apply forall_word_of_ae_ofPath (β := β) n
    simpa only [← hG n] using hΓbound n
  have hGstep : ∀ n (v : Fin n → Dir d) (a : Dir d),
      0 ≤ G (n + 1) (Fin.snoc v a) - G n v ∧ G (n + 1) (Fin.snoc v a) - G n v ≤ q := by
    intro n v a
    have hs := forall_word_of_ae_ofPath (β := β) (n + 1)
      (fun w => 0 ≤ G (n + 1) w - G n (Fin.init w) ∧ G (n + 1) w - G n (Fin.init w) ≤ q)
      (by
        filter_upwards [hΓincr n] with ω hω
        change 0 ≤ G (n + 1) (ofPath (n + 1) ω) - G n (ofPath n ω) ∧
          G (n + 1) (ofPath (n + 1) ω) - G n (ofPath n ω) ≤ q
        simpa only [← hG] using hω) (Fin.snoc v a)
    simpa only [Fin.init_snoc] using hs
  let M (n : ℕ) (v : Fin n → Dir d) : ℝ := (Z n v : ℝ) + F n v - G n v
  have hM : Supermartingale (fun n ω => M n (ofPath n ω)) (pathFiltration d) (pathMeasure β) := by
    convert hsuper using 1
    funext n ω
    change M n (ofPath n ω) = (stoppedClock ζ n ω : ℝ) + stoppedProcess Φ ζ n ω -
      stoppedProcess Γ ζ n ω
    simp only [M, hZ n ω, hF n ω, hG n ω]
  have hdrift : ∀ n (v : Fin n → Dir d),
      (X n v : ℝ) ≤ (∑ a : Dir d, stepWeight β v n a *
        ((G (n + 1) (Fin.snoc v a) - G n v) - (F (n + 1) (Fin.snoc v a) - F n v))) /
        mu β v n := by
    intro n v
    have hw := totalWeight_pos hd hβ v n
    have hs := prefix_step_le_of_supermartingale (β := β) M hM n v
    rw [div_le_iff₀ hw] at hs
    have heq : (∑ a : Dir d, stepWeight β v n a * M (n + 1) (Fin.snoc v a)) +
        (∑ a : Dir d, stepWeight β v n a *
          ((G (n + 1) (Fin.snoc v a) - G n v) - (F (n + 1) (Fin.snoc v a) - F n v))) =
        totalWeight β v n * (M n v + (X n v : ℝ)) := by
      rw [← Finset.sum_add_distrib, totalWeight, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [M, hZstep, Nat.cast_add]
      ring
    rw [mu_eq_totalWeight, le_div_iff₀ hw]
    nlinarith only [heq, hs]
  have hbound := Frozen.time_versus_charge hd hβ F G Z X p q b θ
    hZ0 hXle hZstep hF0 hG0 hFrange hGstep hGbound hdrift rfl
  refine ⟨fun N => ?_, fun N s hs => ?_⟩
  · simp_rw [hZ N]
    exact (integral_comp_ofPath (β := β) N (fun v => Real.exp (θ * (Z N v : ℝ) / 2))).le.trans
      (hbound.1 N)
  · simp_rw [hZ N]
    rw [pathMeasure_event (β := β) N (fun v => 4 * b + s ≤ (Z N v : ℝ))]
    exact ENNReal.ofReal_le_ofReal (hbound.2 N s hs)

end ORRW
