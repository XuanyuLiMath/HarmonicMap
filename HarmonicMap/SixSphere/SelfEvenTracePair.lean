module

public import HarmonicMap.SixSphere.SelfEvenConstant
import HarmonicMap.SixSphere.SelfRotationMass
import HarmonicMap.Analysis.BandOperator
import HarmonicMap.Analysis.L2Parseval
import HarmonicMap.Analysis.QuadraticLadder
import HarmonicMap.Sphere.DirStep
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Trace pairing of two quadratic products

III.3C.4, `main.tex` lines 12745–12792. Lower each quadratic twice
against a constant. In the isometric matrix normalization the resulting
two entries carry the joint factor 2/63.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem even_trace_lower (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {ψ z : 𝓛} (hψ : ψ ∈ sphericalHarmonic 6 2) (hz : z ∈ sphericalHarmonic 6 0)
    (i j : Fin 7) :
    ⟪sphereMul 6 (e i) (sphereMul 6 (e j) ψ), z⟫ =
      ⟪z, dirStep 6 0 (e j) (dirStep 6 1 (e i) ψ)⟫ := by
  rw [sphereMul_symm, sphereMul_symm, real_inner_comm, sphereMul_comm (e j) (e i)]
  exact self_rotation_lower_pair (j := 0) (e j) (e i) hz hψ

/-- Pairing with the constant projection gives the weighted trace times one entry. -/
theorem self_even_trace_pair (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (c : Fin 7 → ℝ)
    {φ ψ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2) (hψ : ψ ∈ sphericalHarmonic 6 2)
    (i j : Fin 7) :
    let Q := quadraticOp (fun k => sphereMul 6 (e k)) c
    ⟪sphereMul 6 (e i) (sphereMul 6 (e j) ψ), (sphericalHarmonic 6 0).starProjection (Q φ)⟫ =
      2 / 63 * (∑ k, c k * selfEvenEntry e φ k k) * selfEvenEntry e ψ i j := by
  intro Q
  have hz := dirStep_mem (d := 6) 0 (e j) (dirStep 6 1 (e i) ψ)
  rw [even_trace_lower e hψ (Submodule.starProjection_apply_mem _ _) i j,
    real_inner_comm, inner_starProjection_of_mem hz]
  unfold Q
  rw [quadraticOp_apply, inner_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_right, real_inner_comm, even_trace_lower e hφ hz k k,
    inner_eq_integral_of_aeeq _ _ (self_even_entry e hψ i j).1 (self_even_entry e hφ k k).1]
  simp only [integral_const, probReal_univ, one_smul]
  rw [div_mul_div_comm, ← sq, Real.sq_sqrt (by norm_num)]
  ring

end HarmonicMap
