module

public import ORRW.Support.PathFirstCrossing

@[expose] public section

/-!
# Accumulated charge on infinite paths

The finite-word charge is consistent under restriction and gives the
simultaneous charge bound on the canonical path space.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open LatticeProb MeasureTheory

namespace ORRW

variable {d : ℕ}

/-- The accumulated charge of the prefix through time `n`. -/
noncomputable def pathCharge (β : ℝ) (n : ℕ) (ω : ℕ → Dir d) : ℝ :=
  Gamma β (ofPath n ω) n

/-- Charge through time `j` is independent of any later prefix. -/
theorem Gamma_ofPath_eq_pathCharge (hd : 0 < d) (β : ℝ) (ω : ℕ → Dir d)
    {n j : ℕ} (hj : j ≤ n) :
    Gamma β (ofPath n ω) j = pathCharge β j ω := by
  induction n with
  | zero =>
      obtain rfl := Nat.eq_zero_of_le_zero hj
      rfl
  | succ n ih =>
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · rfl
      · have hjn := Nat.le_of_lt_succ hj
        have hword : ofPath (n + 1) ω = Fin.snoc (ofPath n ω) (ω n) := by
          symm
          exact Fin.snoc_init_self (ofPath (n + 1) ω)
        rw [hword, Support.Gamma_snoc hd β (ofPath n ω) (ω n) j hjn]
        exact ih hjn

/-- The charge starts at zero. -/
theorem pathCharge_zero (β : ℝ) (ω : ℕ → Dir d) : pathCharge β 0 ω = 0 := rfl

/-- The path charge follows the source recurrence, with the new-edge indicator
computed from the actual edge sets of the path. -/
theorem pathCharge_succ (hd : 0 < d) (β : ℝ) (n : ℕ) (ω : ℕ → Dir d) :
    pathCharge β (n + 1) ω = pathCharge β n ω +
      (if (pathEdgeSet n ω).card < (pathEdgeSet (n + 1) ω).card then 1 else 0) *
        (gamma β (ofPath n ω) n +
          2 * (d : ℝ) * u (S (ofPath (n + 1) ω) (n + 1)) (pathPos (n + 1) ω)) := by
  have hword : ofPath (n + 1) ω = Fin.snoc (ofPath n ω) (ω n) := by
    symm
    exact Fin.snoc_init_self (ofPath (n + 1) ω)
  have hgamma : gamma β (ofPath (n + 1) ω) n = gamma β (ofPath n ω) n := by
    rw [hword, Support.gamma_snoc hd β (ofPath n ω) (ω n) le_rfl]
  have heta : eta (ofPath (n + 1) ω) (n + 1) =
      (if (pathEdgeSet n ω).card < (pathEdgeSet (n + 1) ω).card then 1 else 0) := by
    unfold eta
    rw [Nat.add_sub_cancel, E_ofPath_eq_pathEdgeSet ω (Nat.le_succ n)]
    rfl
  have hphi : Phi (ofPath (n + 1) ω) (n + 1) =
      2 * (d : ℝ) * u (S (ofPath (n + 1) ω) (n + 1)) (pathPos (n + 1) ω) := by
    unfold Phi
    rw [pos_ofPath_eq_pathPos ω (le_refl (n + 1))]
  change Gamma β (ofPath (n + 1) ω) (n + 1) = _
  rw [Gamma, Gamma_ofPath_eq_pathCharge hd β ω (Nat.le_succ n), heta, hgamma, hphi]

/-- The charge bound holds for every path and every time with a constant
depending only on the dimension. -/
theorem pathCharge_le (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, 1 ≤ β → ∀ ω : ℕ → Dir d, ∀ n : ℕ,
      pathCharge β n ω ≤ C * β * ((pathEdgeSet n ω).card : ℝ) ^
        (1 + (1 : ℝ) / (d : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := Frozen.accumulated_charge hd
  exact ⟨C, hC, fun β hβ ω n => hbound β hβ n (ofPath n ω) n⟩

/-- The charge bound holds almost surely at all times on one event. -/
theorem pathCharge_le_ae (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, ∀ hβ : 1 ≤ β,
      ∀ᵐ ω ∂(@pathMeasure d ⟨by omega⟩ β ⟨hβ⟩), ∀ n : ℕ,
        pathCharge β n ω ≤ C * β * ((pathEdgeSet n ω).card : ℝ) ^
          (1 + (1 : ℝ) / (d : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := pathCharge_le hd
  exact ⟨C, hC, fun β hβ => Filter.Eventually.of_forall (hbound β hβ)⟩

end ORRW
