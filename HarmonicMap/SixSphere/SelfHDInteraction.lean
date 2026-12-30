module

public import HarmonicMap.Defs.SelfHD
public import HarmonicMap.SixSphere.SelfAWFourContinuous
public import HarmonicMap.SixSphere.SelfModeTrace
import Mathlib.Tactic.Ring

/-!
# Angular integration of the adjacent density

III.4G.4 of `main.tex`. Pair the weighted derivative
with the position and distribute the four terms of (2B.2).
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
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)

private theorem hd_integrate_four {A B C D : 𝕋 → ℝ} (a b c : ℝ)
    (ha : Continuous A) (hb : Continuous B) (hc : Continuous C) (hd : Continuous D) :
    a * (∫ η, A η ∂σ) + (∫ η, B η ∂σ) + b * (∫ η, C η ∂σ) - c * (∫ η, D η ∂σ) =
      ∫ η, a * A η + B η + b * C η - c * D η ∂σ := by
  have ia := (integrable_sphere_of_continuous 5 _ ha).const_mul a
  have ib := integrable_sphere_of_continuous 5 _ hb
  have ic := (integrable_sphere_of_continuous 5 _ hc).const_mul b
  have id := (integrable_sphere_of_continuous 5 _ hd).const_mul c
  have i : Integrable (fun η => a * A η + B η) σ := ia.add ib
  have j : Integrable (fun η => a * A η + B η + b * C η) σ := i.add ic
  rw [integral_sub j id, integral_add i ic, integral_add ia ib]
  simp only [integral_const_mul]

/-- The derivative appears with its original sign, before the parity decomposition. -/
theorem self_hd_interaction (p D : 𝔽 → 𝔽) (z : ℝ) (b v : 𝔽)
    (hf : ContDiffOn ℝ ∞ (homExt (fun w => p w - w)) {0}ᶜ)
    (hd : Continuous fun η : 𝕋 => D η) :
    let q := fun w => p w - w
    let r := Real.sqrt (1 - z ^ 2)
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let J := selfWJCoeffB r • b + selfWJCoeffV r • v
    let M := 63.75 * (1 + 0.10 * z ^ 2) * r
    let d := selfPairDOne b v z
    let S := M • j + selfPairP b v z - (8 : ℝ) • d
    let e := EuclideanSpace.basisFun (Fin 6) ℝ
    let tr := fun η : 𝕋 => ∑ i, (⟪fderiv ℝ (homExt q) η (e i), e i⟫ : ℝ)
    selfHDInteraction q D z b v =
      ∫ η : 𝕋, 1 / 2 * ⟪(η : 𝔽), J⟫ * ‖q η‖ ^ 2 +
        ⟪q η, S⟫ * (⟪(η : 𝔽), p η⟫ - 1) + 2 * ⟪q η, d⟫ * tr η -
        2 * z * ⟪q η, selfPairD b v z⟫ * ⟪(η : 𝔽), D η⟫ ∂σ := by
  intro q r j J M d S e tr
  have cq : Continuous fun η : 𝕋 => q η := continuous_sphere_restrict hf.continuousOn
  have ct : Continuous tr := by
    have he : tr = fun η : 𝕋 => (⟪(η : 𝔽), currentOperator q η⟫ : ℝ) :=
      funext (self_mode_trace hf)
    rw [he]
    exact continuous_subtype_val.inner (self_aw_four_continuous hf)
  have h (a : 𝔽) : Continuous (fun η : 𝕋 => (⟪q η, a⟫ : ℝ)) := cq.inner continuous_const
  have c : Continuous (fun η : 𝕋 => (⟪(η : 𝔽), J⟫ : ℝ)) :=
    continuous_subtype_val.inner continuous_const
  refine (hd_integrate_four (1 / 2) 2 (2 * z) (c.mul (cq.norm.pow 2))
    ((continuous_subtype_val.inner (𝕜 := ℝ) cq).mul (h S)) (ct.mul (h d))
    ((continuous_subtype_val.inner (𝕜 := ℝ) hd).mul (h (selfPairD b v z)))).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  have he : (⟪(η : 𝔽), q η⟫ : ℝ) = ⟪(η : 𝔽), p η⟫ - 1 := by
    rw [show q η = p η - (η : 𝔽) from rfl, inner_sub_right, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.mp η.2, one_pow]
  dsimp only [Pi.mul_apply, Pi.pow_apply]
  rw [he]
  ring

end HarmonicMap
