module

public import HarmonicMap.Defs.SelfHD
public import HarmonicMap.SixSphere.SelfAWFourContinuous
import HarmonicMap.Link.Hessian
import Mathlib.Tactic.Ring

/-!
# Recovering the angular trial density

III.4G.4 of `main.tex`. Undo the angular integrations
and restore the tangential part of the target in (W7).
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

private theorem hd_trial_mean {K G M C H : 𝕋 → ℝ}
    (ik : Integrable K σ) (ig : Integrable G σ) (im : Integrable M σ)
    (ic : Integrable C σ) (ih : Integrable H σ) (B A l D V : ℝ) :
    B * (∫ η, K η ∂σ) +
      (A * ((∫ η, G η ∂σ) - 5 * (∫ η, M η ∂σ)) +
        l * ((∫ η, C η ∂σ) - 5 * (∫ η, M η ∂σ)) - D * (∫ η, M η ∂σ) +
        V * ((∫ η, M η ∂σ) - ∫ η, H η ∂σ)) =
    ∫ η, B * K η + A * (G η - 5 * M η) + l * (C η - 5 * M η) - D * M η +
      V * (M η - H η) ∂σ := by
  have ia : Integrable (fun η => A * (G η - 5 * M η)) σ := (ig.sub (im.const_mul 5)).const_mul A
  have il : Integrable (fun η => l * (C η - 5 * M η)) σ := (ic.sub (im.const_mul 5)).const_mul l
  have iv : Integrable (fun η => V * (M η - H η)) σ := (im.sub ih).const_mul V
  have i₁ : Integrable (fun η => B * K η + A * (G η - 5 * M η)) σ :=
    (ik.const_mul B).add ia
  have i₂ : Integrable (fun η => B * K η + A * (G η - 5 * M η) + l * (C η - 5 * M η)) σ :=
    i₁.add il
  have i₃ : Integrable
      (fun η => B * K η + A * (G η - 5 * M η) + l * (C η - 5 * M η) - D * M η) σ :=
    i₂.sub (im.const_mul D)
  rw [integral_add i₃ iv, integral_sub i₂ (im.const_mul D), integral_add i₁ il,
    integral_add (ik.const_mul B) ia]
  simp only [integral_const_mul, integral_sub ig (im.const_mul 5), integral_sub ic (im.const_mul 5),
    integral_sub im ih]
  ring

private theorem hd_trial_tangent (η : 𝕋) (v : 𝔽) :
    ‖v - (η : 𝔽)‖ ^ 2 - ⟪(η : 𝔽), v - (η : 𝔽)⟫ ^ 2 =
      ‖v - (⟪(η : 𝔽), v⟫ : ℝ) • (η : 𝔽)‖ ^ 2 := by
  simp only [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    inner_sub_right, real_inner_self_eq_norm_sq, real_inner_smul_right,
    real_inner_comm v (η : 𝔽), mem_sphere_zero_iff_norm.mp η.2]
  ring

/-- Evaluate the strong trial at one latitude, with q the displacement of p. -/
theorem self_hd_trial (p D : 𝔽 → 𝔽) (z : ℝ)
    (hf : ContDiffOn ℝ ∞ (homExt (fun w => p w - w)) {0}ᶜ)
    (hd : Continuous fun η : 𝕋 => D η) :
    let q := fun w => p w - w
    let g := fun w => (⟪w, p w⟫ : ℝ)
    let v := fun w => p w - g w • w
    let s := 1 - z ^ 2
    let r := Real.sqrt s
    let k := 1 + 0.10 * z ^ 2
    let J := s * (5.25 * k ^ 2 - 4 * 0.10 * z ^ 2 * k + 4 * 0.10 ^ 2 * z ^ 2 * s)
    let A := 5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) +
      1.14 * (1 - 7 * z ^ 2)
    let B := selfWRBc + 1.14 * s
    let d := r * (39.6812 - 9.8865 * z ^ 2)
    let l := 5.1 * k ^ 2 - 4.5 * 0.68 * k
    selfHDTrial q D z = ∫ η : 𝕋, B * ‖D η‖ ^ 2 +
      A * (gradNormSq (homExt q) η - 5 * ‖q η‖ ^ 2) +
      l * ⟪q η, currentOperator q η - (5 : ℝ) • q η⟫ -
      d * ‖q η‖ ^ 2 + 5.1 * J * ‖v η‖ ^ 2 ∂σ := by
  intro q g v s r k J A B d l
  let V := 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3
  have hv : V = 5.1 * J := by unfold V J s k; ring
  have cf : Continuous fun η : 𝕋 => q η := continuous_sphere_restrict hf.continuousOn
  have ig : Integrable (fun η : 𝕋 => gradNormSq (homExt q) η) σ :=
    integrable_sphere_of_continuousOn 5 _ (continuousOn_gradNormSq hf)
  refine (hd_trial_mean (integrable_sphere_of_continuous 5 _ (hd.norm.pow 2)) ig
    (integrable_sphere_of_continuous 5 _ (cf.norm.pow 2))
    (integrable_sphere_of_continuous 5 _ (cf.inner (𝕜 := ℝ) (self_aw_four_continuous hf)))
    (integrable_sphere_of_continuous 5 _
      ((continuous_subtype_val.inner (𝕜 := ℝ) cf).pow 2)) B A l d V).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  dsimp only [Pi.pow_apply]
  rw [inner_sub_right (x := q η), real_inner_smul_right, real_inner_self_eq_norm_sq, hv]
  rw [show ‖q η‖ ^ 2 - ⟪(η : 𝔽), q η⟫ ^ 2 = ‖v η‖ ^ 2 from hd_trial_tangent η (p η)]

end HarmonicMap
