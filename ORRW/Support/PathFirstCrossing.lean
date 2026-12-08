module

public import ORRW.Support.PathSupermartingale
public import ORRW.Support.WalkOrder
public import Mathlib.Probability.Process.Stopping

@[expose] public section

/-!
# First crossings on the infinite ORRW path space

The first time at which the traversed-edge count reaches a given index is a
stopping time for the position-history filtration.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open LatticeProb MeasureTheory

namespace ORRW

variable {d : ℕ}

/-- The distinct edges traversed through time `n` on the direction path. -/
def pathEdgeSet (n : ℕ) (ω : ℕ → Dir d) : Finset (Sym2 (Site d)) :=
  E (ofPath n ω) n

/-- All prefixes extending a given time have the same edge set at that time. -/
theorem E_ofPath_eq_pathEdgeSet (ω : ℕ → Dir d) {n j : ℕ} (hj : j ≤ n) :
    E (ofPath n ω) j = pathEdgeSet j ω := by
  induction n with
  | zero =>
      obtain rfl := Nat.eq_zero_of_le_zero hj
      rfl
  | succ n ih =>
      rcases Nat.eq_or_lt_of_le hj with rfl | hj
      · rfl
      · have hjn := Nat.le_of_lt_succ hj
        exact (E_init (ofPath (n + 1) ω) hjn).symm.trans (ih hjn)

/-- The first crossing time of the `k`th distinct edge, with value `⊤` if
the path does not cross that many distinct edges. -/
noncomputable def pathSigma (k : ℕ) (ω : ℕ → Dir d) : WithTop ℕ := by
  classical
  exact if h : ∃ n, k ≤ (pathEdgeSet n ω).card then Nat.find h else ⊤

/-- A first crossing has occurred by time `n` exactly when the edge count
at time `n` is at least the requested index. -/
theorem pathSigma_le_iff (k n : ℕ) (ω : ℕ → Dir d) :
    pathSigma k ω ≤ (n : WithTop ℕ) ↔ k ≤ (pathEdgeSet n ω).card := by
  classical
  unfold pathSigma
  split
  next h =>
    change (Nat.find h : ℕ∞) ≤ (n : ℕ∞) ↔ _
    rw [ENat.natCast_le_natCast]
    refine ⟨fun hfind => ?_, Nat.find_min' h⟩
    have hhit := Nat.find_spec h
    rw [← E_ofPath_eq_pathEdgeSet ω hfind] at hhit
    exact hhit.trans (card_E_mono (ofPath n ω) hfind)
  next h =>
    exact ⟨fun hle => (WithTop.not_top_le_coe n hle).elim, fun hk => (h ⟨n, hk⟩).elim⟩

/-- First crossings are stopping times for the path filtration. -/
theorem pathSigma_isStoppingTime (k : ℕ) : IsStoppingTime (pathFiltration d) (pathSigma k) := by
  intro n
  refine ⟨{w : Fin n → Dir d | k ≤ (E w n).card},
    (Set.to_countable _).measurableSet, ?_⟩
  ext ω
  exact (pathSigma_le_iff k n ω).symm

/-- If the horizon contains the crossing, the infinite and finite word
crossing times agree. -/
theorem pathSigma_eq_sigma {k n : ℕ} {ω : ℕ → Dir d}
    (hk : k ≤ (pathEdgeSet n ω).card) :
    pathSigma k ω = (sigma (ofPath n ω) k : WithTop ℕ) := by
  classical
  have h : ∃ j, k ≤ (pathEdgeSet j ω).card := ⟨n, hk⟩
  have hfind : Nat.find h ≤ n := Nat.find_min' h hk
  have hs : sigma (ofPath n ω) k ≤ n := Support.sigma_le_horizon _ hk
  rw [pathSigma, dite_eq_left h]
  suffices Nat.find h = sigma (ofPath n ω) k by
    exact congrArg (fun m : ℕ => (m : WithTop ℕ)) this
  apply le_antisymm
  · apply Nat.find_min' h
    rw [← E_ofPath_eq_pathEdgeSet ω hs]
    exact Support.le_card_E_sigma _ hk
  · apply (sigma_le_iff _ hfind).mpr
    rw [E_ofPath_eq_pathEdgeSet ω hfind]
    exact Nat.find_spec h

/-- At a finite crossing time the edge count is exactly the crossing index. -/
theorem pathEdgeSet_card_pathSigma {k n : ℕ} {ω : ℕ → Dir d}
    (hn : pathSigma k ω = (n : WithTop ℕ)) : (pathEdgeSet n ω).card = k := by
  have hk := (pathSigma_le_iff k n ω).mp hn.le
  have hs : sigma (ofPath n ω) k = n :=
    WithTop.coe_eq_coe.mp ((pathSigma_eq_sigma hk).symm.trans hn)
  have hcard := Support.card_E_sigma (ofPath n ω) hk
  rwa [hs] at hcard

end ORRW
