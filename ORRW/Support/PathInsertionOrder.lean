module

public import ORRW.Support.PathFirstCrossing
public import ORRW.Frozen.Potential.InsertionOrder

@[expose] public section

/-!
# Ordering the range of an infinite path

At a finite first-crossing time the visited sites admit the ordering used in
the insertion argument, with the crossing sites taken from the actual path.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open LatticeProb

namespace ORRW

variable {d : ℕ}

/-- The sites visited by a path through time `n`. -/
def pathRange (n : ℕ) (ω : ℕ → Dir d) : Finset (Site d) :=
  R (ofPath n ω) n

/-- The sites whose incident edges have all been traversed through time `n`. -/
def pathSaturated (n : ℕ) (ω : ℕ → Dir d) : Finset (Site d) :=
  S (ofPath n ω) n

/-- The edge traversed from time `n` to time `n + 1`. -/
def pathEdgeAt (n : ℕ) (ω : ℕ → Dir d) : Sym2 (Site d) :=
  s(pathPos n ω, pathPos (n + 1) ω)

/-- The path range consists exactly of the positions reached through time `n`. -/
theorem pathRange_eq_image (n : ℕ) (ω : ℕ → Dir d) :
    pathRange n ω = (Finset.range (n + 1)).image (fun j => pathPos j ω) := by
  unfold pathRange R
  apply Finset.image_congr
  intro j hj
  exact pos_ofPath_eq_pathPos ω (by simpa using hj)

/-- In positive dimension saturation means that every incident edge was traversed. -/
theorem mem_pathSaturated_iff (hd : 0 < d) (n : ℕ) (ω : ℕ → Dir d) (x : Site d) :
    x ∈ pathSaturated n ω ↔ ∀ a : Dir d, s(x, x + dirVec a) ∈ pathEdgeSet n ω := by
  exact mem_S_iff hd (ofPath n ω) n x

/-- An edge inside a prefix agrees with the edge of the path. -/
theorem edgeAt_ofPath_eq_pathEdgeAt (ω : ℕ → Dir d) {n j : ℕ} (hj : j < n) :
    edgeAt (ofPath n ω) j = pathEdgeAt j ω := by
  simp only [edgeAt, pathEdgeAt, pos_ofPath_eq_pathPos ω (Nat.le_of_lt hj),
    pos_ofPath_eq_pathPos ω (Nat.succ_le_iff.mpr hj)]

/-- The range through a time inside a prefix agrees with the path range. -/
theorem R_ofPath_eq_pathRange (ω : ℕ → Dir d) {n j : ℕ} (hj : j ≤ n) :
    R (ofPath n ω) j = pathRange j ω := by
  unfold R pathRange
  apply Finset.image_congr
  intro i hi
  have hij : i ≤ j := by simpa using hi
  rw [pos_ofPath_eq_pathPos ω (hij.trans hj), pos_ofPath_eq_pathPos ω hij]

/-- Saturation inside a prefix agrees with saturation on the path. -/
theorem S_ofPath_eq_pathSaturated (ω : ℕ → Dir d) {n j : ℕ} (hj : j ≤ n) :
    S (ofPath n ω) j = pathSaturated j ω := by
  unfold pathSaturated S
  rw [R_ofPath_eq_pathRange ω hj, E_ofPath_eq_pathEdgeSet ω hj]
  rfl

/-- If the `k`th crossing is finite, the range at that crossing has at most
`k + 1` sites and has an ordering satisfying both saturation inclusions and
the distinctness of saturated arrivals. The times are actual finite values of
`pathSigma` at every index through `k`. -/
theorem path_insertion_order (hd : 1 ≤ d) (ω : ℕ → Dir d) (k : ℕ)
    (hk : 1 ≤ k) (hfin : pathSigma k ω < ⊤) :
    ∃ t : ℕ → ℕ,
      (∀ j ≤ k, pathSigma j ω = (t j : WithTop ℕ)) ∧
      (pathRange (t k) ω).card ≤ k + 1 ∧
      ∃ x : Fin (pathRange (t k) ω).card → Site d,
        Function.Injective x ∧
        Finset.image x Finset.univ = pathRange (t k) ω ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ k → ∀ i : Fin (pathRange (t k) ω).card,
          pathPos (t j - 1) ω = x i →
          pathSaturated (t (j - 1)) ω ⊆ (Finset.Iio i).image x) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ k → ∀ i : Fin (pathRange (t k) ω).card,
          pathPos (t j) ω ∈ pathSaturated (t j) ω → pathPos (t j) ω = x i →
          pathSaturated (t j) ω ⊆ insert (x i) ((Finset.Iio i).image x)) ∧
        (∀ j₁ j₂ : ℕ, 1 ≤ j₁ → j₁ ≤ k → 1 ≤ j₂ → j₂ ≤ k →
          pathPos (t j₁) ω ∈ pathSaturated (t j₁) ω →
          pathPos (t j₂) ω ∈ pathSaturated (t j₂) ω →
          pathPos (t j₁) ω = pathPos (t j₂) ω → j₁ = j₂) := by
  classical
  obtain ⟨N, hN⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt hfin)
  have hkN : k ≤ (E (ofPath N ω) N).card :=
    (pathSigma_le_iff k N ω).mp hN.symm.le
  let t : ℕ → ℕ := sigma (ofPath N ω)
  have ht (j : ℕ) (hj : j ≤ k) : pathSigma j ω = (t j : WithTop ℕ) :=
    pathSigma_eq_sigma (hj.trans hkN)
  have htN (j : ℕ) (hj : j ≤ k) : t j ≤ N :=
    Support.sigma_le_horizon _ (hj.trans hkN)
  have hR : R (ofPath N ω) (t k) = pathRange (t k) ω :=
    R_ofPath_eq_pathRange ω (htN k le_rfl)
  have hS (j : ℕ) (hj : j ≤ k) :
      S (ofPath N ω) (t j) = pathSaturated (t j) ω :=
    S_ofPath_eq_pathSaturated ω (htN j hj)
  have hpos (j : ℕ) (hj : j ≤ k) :
      pos (ofPath N ω) (t j) = pathPos (t j) ω :=
    pos_ofPath_eq_pathPos ω (htN j hj)
  have hpred (j : ℕ) (hj : j ≤ k) :
      pos (ofPath N ω) (t j - 1) = pathPos (t j - 1) ω :=
    pos_ofPath_eq_pathPos ω (le_trans (Nat.sub_le _ _) (htN j hj))
  have hfrozen := Frozen.insertion_order hd (ofPath N ω) k hk hkN
  change (R (ofPath N ω) (t k)).card ≤ k + 1 ∧ _ at hfrozen
  rw [hR] at hfrozen
  obtain ⟨hc, x, hxi, hxe, hv, hw, hwneq⟩ := hfrozen
  refine ⟨t, ht, hc, x, hxi, hxe, ?_, ?_, ?_⟩
  · intro j hj hjk i hvi
    have h := hv j hj hjk i
    rw [hpred j hjk, hS (j - 1) (by omega)] at h
    exact h hvi
  · intro j hj hjk i hmem hwi
    have h := hw j hj hjk i
    rw [hpos j hjk, hS j hjk] at h
    exact h hmem hwi
  · intro j₁ j₂ hj₁ hj₁k hj₂ hj₂k hm₁ hm₂ heq
    have h := hwneq j₁ j₂ hj₁ hj₁k hj₂ hj₂k
    rw [hpos j₁ hj₁k, hpos j₂ hj₂k, hS j₁ hj₁k, hS j₂ hj₂k] at h
    exact h hm₁ hm₂ heq

end ORRW
