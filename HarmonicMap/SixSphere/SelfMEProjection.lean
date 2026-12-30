module

public import HarmonicMap.SixSphere.SelfLUMean
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Pairing with the projected matrix in (6B.6)

III.6B.4 of `main.tex`. The scalar test is a linear combination
of the two moments preserved by the entrywise projection.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The projection preserves the pairing of a scalar entry with any low-mode test. -/
theorem self_me_projection_entry (a : 𝔼) (ha : ‖a‖ = 1) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1) 1)) (x y : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, (x + (t ^ 2 - 1 / 7) * y) * selfLEProj ν g t ∂ν) =
      ∫ t, (x + (t ^ 2 - 1 / 7) * y) * g t ∂ν := by
  intro ν
  have split (G : ℝ → ℝ) (hG : ContinuousOn G (Icc (-1) 1)) :
      (∫ t, (x + (t ^ 2 - 1 / 7) * y) * G t ∂ν) =
        x * (∫ t, G t ∂ν) + y * (∫ t, (t ^ 2 - 1 / 7) * G t ∂ν) := by
    have hq : ContinuousOn (fun t : ℝ => (t ^ 2 - 1 / 7) * G t) (Icc (-1) 1) := by fun_prop
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((self_pair_integrable a ha hG).const_mul x)
        ((self_pair_integrable a ha hq).const_mul y)]
    exact integral_congr_ae (ae_of_all _ fun t => by ring)
  obtain ⟨h₀, h₂, -⟩ := self_le_proj a ha g
  rw [split _ (self_le_proj_continuous ν g).continuousOn, split _ hg, h₀, h₂]

/-- A linear functional tested against the two low modes sees only the projection. -/
theorem self_me_projection (a : 𝔼) (ha : ‖a‖ = 1) {S : ℝ → 𝕄}
    (hs : ContinuousOn S (Icc (-1) 1)) (f : 𝕄 →L[ℝ] ℝ) (x y : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, (x + (t ^ 2 - 1 / 7) * y) * f (selfLEMat ν S t) ∂ν) =
      ∫ t, (x + (t ^ 2 - 1 / 7) * y) * f (S t) ∂ν := by
  intro ν
  let w := fun t : ℝ => x + (t ^ 2 - 1 / 7) * y
  have hw : ContinuousOn w (Icc (-1) 1) := by unfold w; fun_prop
  have hP : ContinuousOn (fun t => w t • selfLEMat ν S t) (Icc (-1) 1) :=
    hw.smul (self_le_mat_continuous ν S).continuousOn
  have hS : ContinuousOn (fun t => w t • S t) (Icc (-1) 1) := hw.smul hs
  have hm : (∫ t, w t • selfLEMat ν S t ∂ν) = ∫ t, w t • S t ∂ν := by
    ext i j
    rw [self_lu_entry a ha hP i j, self_lu_entry a ha hS i j]
    exact self_me_projection_entry a ha (self_le_mat_entry hs i j) x y
  have h := (f.integral_comp_comm (self_xo_integrable a ha hP)).trans
    ((congrArg f hm).trans (f.integral_comp_comm (self_xo_integrable a ha hS)).symm)
  refine Eq.trans ?_ (h.trans ?_)
  · exact integral_congr_ae (ae_of_all _ fun t => (f.map_smul (w t) (selfLEMat ν S t)).symm)
  · exact integral_congr_ae (ae_of_all _ fun t => f.map_smul (w t) (S t))

end HarmonicMap
