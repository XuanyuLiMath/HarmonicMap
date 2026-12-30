module

public import HarmonicMap.SixSphere.SelfNBAdd
public import HarmonicMap.SixSphere.SelfMZNorm
public import HarmonicMap.SixSphere.SelfLRTail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The combined lowering remainder

III.7B.3 of `main.tex`. The norm bound on the diagonal map
also controls its contribution on the high radial modes.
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

/-- The tail norm of y + S d is at most the sum of the two scaled tail bounds. -/
theorem self_nc_tail (a : 𝔼) (ha : ‖a‖ = 1) {x y : ℝ → 𝔽}
    (hx : ContinuousOn x (Icc (-1) 1)) (hy : ContinuousOn y (Icc (-1) 1))
    (L : 𝔽 →L[ℝ] 𝔽) {s u w : ℝ} (hs : 0 ≤ s)
    (hl : ∀ z, ‖L z‖ ≤ s * ‖z‖) (hu : 0 ≤ u) (hw : 0 ≤ w) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, ‖selfLRTail ν x t‖ ^ 2 ∂ν) ≤ u ^ 2 →
    (∫ t, ‖selfLRTail ν y t‖ ^ 2 ∂ν) ≤ w ^ 2 →
    (∫ t, ‖selfLRTail ν (fun z => x z + L (y z)) t‖ ^ 2 ∂ν) ≤ (u + s * w) ^ 2 := by
  intro ν h₁ h₂
  let X := selfLRTail ν x
  let Y := selfLRTail ν y
  have hX := self_lr_tail_continuous ν hx
  have hY := self_lr_tail_continuous ν hy
  have hi : Integrable (fun t => ‖X t + L (Y t)‖ ^ 2) ν :=
    self_pair_integrable a ha ((hX.add (L.continuous.comp_continuousOn hY)).norm.pow 2)
  have hj : Integrable (fun t => ‖‖X t‖ • (1 : ℝ) + ‖Y t‖ • s‖ ^ 2) ν :=
    self_pair_integrable a ha (((hX.norm.smul continuousOn_const).add
      (hY.norm.smul continuousOn_const)).norm.pow 2)
  have h := self_mz_norm a ha hX.norm hY.norm (1 : ℝ) s hu hw
    (by simpa only [norm_norm] using h₁) (by simpa only [norm_norm] using h₂)
  rw [norm_one, mul_one, Real.norm_eq_abs, abs_of_nonneg hs, mul_comm w s] at h
  have he := (self_nb_add a ha hx hy L).2.1
  refine le_trans (le_of_eq ?_) ((integral_mono hi hj ?_).trans h)
  · exact integral_congr_ae (ae_of_all _ fun t => congrArg (fun z : 𝔽 => ‖z‖ ^ 2) (he t))
  · intro t
    apply pow_le_pow_left₀ (norm_nonneg _)
    rw [smul_eq_mul, smul_eq_mul, mul_one, Real.norm_eq_abs]
    exact (norm_add_le _ _).trans ((add_le_add le_rfl ((hl _).trans
      (le_of_eq (mul_comm _ _)))).trans (le_abs_self _))

end HarmonicMap
