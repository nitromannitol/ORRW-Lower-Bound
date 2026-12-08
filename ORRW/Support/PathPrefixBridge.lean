module

public import ORRW.Support.PathSupermartingale
public import Mathlib.MeasureTheory.Function.FactorsThrough

@[expose] public section

/-!
# Finite-prefix bridges for path processes

A function measurable in the path filtration depends only on its finite prefix.
The supermartingale inequality gives a one-step comparison at every prefix.
-/

open MeasureTheory ProbabilityTheory Finset

namespace ORRW

variable {d : ℕ}

/-- A function measurable at time `n` factors through the prefix of length `n`. -/
theorem exists_eq_comp_ofPath {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (hd : 0 < d) (n : ℕ) (f : (ℕ → Dir d) → α)
    (hf : Measurable[pathFiltration d n] f) :
    ∃ F : (Fin n → Dir d) → α, ∀ ω, f ω = F (ofPath n ω) := by
  let a : Dir d := (⟨0, hd⟩, false)
  let F := Function.extend (ofPath (d := d) n) f (fun _ => f (fun _ => a))
  refine ⟨F, fun ω => ?_⟩
  exact (hf.factorsThrough.extend_apply (fun _ => f (fun _ => a)) ω).symm

/-- A path supermartingale given by prefix functions satisfies the one-step
comparison at every finite word. -/
theorem prefix_step_le_of_supermartingale [Fact (0 < d)] {β : ℝ} [Fact (1 ≤ β)]
    (X : ∀ n : ℕ, (Fin n → Dir d) → ℝ)
    (hX : Supermartingale (fun n ω => X n (ofPath n ω))
      (pathFiltration d) (pathMeasure β)) (n : ℕ) (v : Fin n → Dir d) :
    (∑ a : Dir d, stepWeight β v n a * X (n + 1) (Fin.snoc v a)) /
      totalWeight β v n ≤ X n v := by
  classical
  let A : Set (ℕ → Dir d) := ofPath n ⁻¹' {v}
  have hA : MeasurableSet[pathFiltration d n] A :=
    ⟨{v}, measurableSet_singleton v, rfl⟩
  have hAm : MeasurableSet A := (measurable_ofPath n) (measurableSet_singleton v)
  have h := hX.setIntegral_le (Nat.le_succ n) hA
  rw [← integral_indicator hAm, ← integral_indicator hAm] at h
  have hleft : A.indicator (fun ω => X (n + 1) (ofPath (n + 1) ω)) =
      fun ω => if Fin.init (ofPath (n + 1) ω) = v then
        X (n + 1) (ofPath (n + 1) ω) else 0 := by
    funext ω
    simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, A]
    rfl
  have hright : A.indicator (fun ω => X n (ofPath n ω)) =
      fun ω => if ofPath n ω = v then X n (ofPath n ω) else 0 := by
    funext ω
    simp only [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, A]
  rw [hleft, hright] at h
  change (∫ ω, (fun w : Fin (n + 1) → Dir d =>
    if Fin.init w = v then X (n + 1) w else 0) (ofPath (n + 1) ω) ∂(pathMeasure β)) ≤
    (∫ ω, (fun w : Fin n → Dir d => if w = v then X n w else 0)
      (ofPath n ω) ∂(pathMeasure β)) at h
  rw [integral_comp_ofPath (β := β) (n + 1)
      (fun w => if Fin.init w = v then X (n + 1) w else 0),
    integral_comp_ofPath (β := β) n (fun w => if w = v then X n w else 0),
    expect_snoc] at h
  simp only [Fin.init_snoc, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h
  have hs : (∑ w : Fin n → Dir d, ∑ a : Dir d,
      if w = v then prob β w * (stepWeight β w n a / totalWeight β w n) *
        X (n + 1) (Fin.snoc w a) else 0) =
      ∑ a : Dir d, prob β v * (stepWeight β v n a / totalWeight β v n) *
        X (n + 1) (Fin.snoc v a) := by
    rw [Finset.sum_eq_single v]
    · simp only [ite_true]
    · intro w _ hw
      simp only [hw, ite_false, Finset.sum_const_zero]
    · simp only [Finset.mem_univ, not_true_eq_false, IsEmpty.forall_iff]
  rw [hs] at h
  have hp := prob_pos (Fact.out : 0 < d) (Fact.out : 1 ≤ β) v
  apply le_of_mul_le_mul_left _ hp
  calc
    prob β v * ((∑ a : Dir d, stepWeight β v n a * X (n + 1) (Fin.snoc v a)) /
        totalWeight β v n) =
        ∑ a : Dir d, prob β v * (stepWeight β v n a / totalWeight β v n) *
          X (n + 1) (Fin.snoc v a) := by
            rw [Finset.sum_div, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a _
            ring
    _ ≤ prob β v * X n v := h

end ORRW
