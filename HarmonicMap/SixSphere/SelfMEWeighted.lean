module

public import HarmonicMap.Defs.SelfME
public import HarmonicMap.SixSphere.SelfMEProjection
public import HarmonicMap.SixSphere.SelfLEAct
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# The two low moments of a column

III.6B.4 of `main.tex`. The scaled action is linear in the scalar
and the two matrix coefficients separately.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem me_test (b p : 𝔽) (c : ℝ) :
    ∃ f : 𝕄 →L[ℝ] ℝ, ∀ T, f T = c * ⟪toEuclideanLin T b, p⟫ := by
  let A : 𝕄 →ₗ[ℝ] 𝔽 :=
    { toFun := fun T => toEuclideanLin T b
      map_add' := fun T U => by rw [map_add]; rfl
      map_smul' := fun c T => by rw [map_smul]; rfl }
  refine ⟨c • ((innerSL ℝ p).comp A.toContinuousLinearMap), fun T => ?_⟩
  exact congrArg (c * ·) (real_inner_comm (toEuclideanLin T b) p)

/-- Scaling the three coefficients preserves both projected moments. -/
theorem self_me_weighted (a : 𝔼) (ha : ‖a‖ = 1) (b p : 𝔽) (x y z i j : ℝ)
    {h : ℝ → ℝ} {S N : ℝ → 𝕄} (hh : ContinuousOn h (Icc (-1) 1))
    (hs : ContinuousOn S (Icc (-1) 1)) (hn : ContinuousOn N (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let w := fun t : ℝ => i + (t ^ 2 - 1 / 7) * j
    (∫ t, w t * ⟪selfMEAct x y z (selfLEProj ν h t) (selfLEMat ν S t)
      (selfLEMat ν N t) b, p⟫ ∂ν) =
      ∫ t, w t * ⟪selfMEAct x y z (h t) (S t) (N t) b, p⟫ ∂ν := by
  intro ν w
  obtain ⟨f, hf⟩ := me_test b p (y * Real.sqrt (6 / 5))
  obtain ⟨g, hg⟩ := me_test b p (z * Real.sqrt 2)
  have hw : ContinuousOn w (Icc (-1) 1) := by unfold w; fun_prop
  have split {H : ℝ → ℝ} {A B : ℝ → 𝕄} (ch : ContinuousOn H (Icc (-1) 1))
      (ca : ContinuousOn A (Icc (-1) 1)) (cb : ContinuousOn B (Icc (-1) 1)) :
      (∫ t, w t * ⟪selfMEAct x y z (H t) (A t) (B t) b, p⟫ ∂ν) =
        (x * ⟪b, p⟫) * (∫ t, w t * H t ∂ν) + (∫ t, w t * f (A t) ∂ν) -
          (∫ t, w t * g (B t) ∂ν) := by
    have i₀ : Integrable (fun t => x * ⟪b, p⟫ * (w t * H t)) ν :=
      (self_pair_integrable a ha (hw.mul ch)).const_mul (x * ⟪b, p⟫)
    have i₁ : Integrable (fun t => w t * f (A t)) ν :=
      self_pair_integrable a ha (hw.mul (f.continuous.comp_continuousOn ca))
    have i₂ : Integrable (fun t => w t * g (B t)) ν :=
      self_pair_integrable a ha (hw.mul (g.continuous.comp_continuousOn cb))
    rw [← integral_const_mul, ← integral_add i₀ i₁, ← integral_sub (i₀.fun_add i₁) i₂]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [selfMEAct, selfLEAct, map_smul, LinearMap.smul_apply, inner_sub_left,
      inner_add_left, real_inner_smul_left, hf, hg]
    ring
  rw [split (self_le_proj_continuous ν h).continuousOn
    (self_le_mat_continuous ν S).continuousOn (self_le_mat_continuous ν N).continuousOn,
    split hh hs hn]
  unfold w ν
  rw [self_me_projection_entry a ha hh i j, self_me_projection a ha hs f i j,
    self_me_projection a ha hn g i j]

end HarmonicMap
