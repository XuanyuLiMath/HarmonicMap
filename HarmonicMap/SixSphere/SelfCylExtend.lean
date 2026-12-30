module

public import HarmonicMap.SixSphere.SelfCylLift

/-!
# Extension of a finite angular expansion

III.2A.1 and III.4E.3 of `main.tex`. Multiply the
lifted harmonic by powers of the height coordinate, then use
linearity to treat a finite expansion.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- A radius-weighted angular harmonic times the nth power of height lifts to the sphere. -/
theorem self_cyl_extend_atom (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (n : ℕ) {k : ℕ} {v : 𝓗} (hv : v ∈ sphericalHarmonic 5 k) :
    ∃ φ ∈ selfCylRound (n + k), selfCylProfile e φ (selfCylAtom n k v) := by
  induction n with
  | zero =>
    rw [zero_add]
    exact self_cyl_lift e hv
  | succ n ih =>
    obtain ⟨φ, hφ, h⟩ := ih
    rw [Nat.succ_add]
    refine ⟨_, self_cyl_round_mul hφ (e (Fin.last 6)), ?_⟩
    have he : selfCylAtom (n + 1) k v = fun z : ℝ => z • selfCylAtom n k v z := by
      funext z
      by_cases hz : z ∈ Icc (-1 : ℝ) 1
      · simp only [selfCylAtom, ite_eq_left hz, pow_succ', mul_assoc, smul_smul]
      · simp only [selfCylAtom, ite_eq_right hz, smul_zero]
    rw [he]
    exact self_cyl_profile_last h

/-- The full angular span through degree j comes from the round span through j. -/
theorem self_cyl_extend (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {j : ℕ} {U : ℝ → 𝓗} (hU : U ∈ selfCylSpan j) :
    ∃ φ ∈ selfCylRound j, selfCylProfile e φ U := by
  unfold selfCylSpan at hU
  induction hU using Submodule.span_induction with
  | mem U h =>
    obtain ⟨n, k, hnk, v, hv, rfl⟩ := h
    obtain ⟨φ, hp, hr⟩ := self_cyl_extend_atom e n hv
    exact ⟨φ, self_cyl_round_mono hnk hp, hr⟩
  | zero => exact ⟨0, Submodule.zero_mem _, self_cyl_profile_zero e⟩
  | add U W _ _ h h' =>
    obtain ⟨φ, hp, hr⟩ := h
    obtain ⟨ψ, hq, hs⟩ := h'
    exact ⟨φ + ψ, Submodule.add_mem _ hp hq, self_cyl_profile_add hr hs⟩
  | smul c U _ h =>
    obtain ⟨φ, hp, hr⟩ := h
    exact ⟨c • φ, Submodule.smul_mem _ c hp, self_cyl_profile_smul c hr⟩

end HarmonicMap
