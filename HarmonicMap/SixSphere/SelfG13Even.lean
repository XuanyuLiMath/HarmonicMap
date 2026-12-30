module

public import HarmonicMap.SixSphere.SelfStressExterior
public import HarmonicMap.Defs.SixSphereExterior
import HarmonicMap.SixSphere.EvenOddPart

/-!
# The even exterior increment for (G13)

III.1.21, `main.tex` lines 9281–9295. In the weighted exterior
estimate take `η = 1`. The shifted corrections lie in `[0, .285]`,
so the two losses are at most .201 and .754.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))
local notation "𝕊" => sphere (0 : 𝔼) 1

private theorem g_thirteen_even_point (v w p : 𝔼)
    (h : ⟪v, p⟫ * ⟪w, p⟫ - ⟪v, w⟫ * ‖p‖ ^ 2 ≤
      (0.285 / (4 * 1) - 0.015) * ⟪v, p⟫ ^ 2 +
        (1 * 0.015 - ((1 - 1) * 0.030 + 1 * 0.015) * (1 - ‖v‖ ^ 2)) * ‖p‖ ^ 2) :
    0.2008125 * ((1 - ‖v‖ ^ 2) * ‖p‖ ^ 2) - 0.201 * ‖p‖ ^ 2 - 0.754 * ⟪v, p⟫ ^ 2 ≤
      26.25 * 0.425 * ((‖(0.60 : ℝ) • v + w‖ ^ 2 * ‖p‖ ^ 2 -
        ⟪(0.60 : ℝ) • v + w, p⟫ ^ 2) -
        (‖(0.60 : ℝ) • v‖ ^ 2 * ‖p‖ ^ 2 - ⟪(0.60 : ℝ) • v, p⟫ ^ 2)) := by
  have hw : ⟪w, p⟫ ^ 2 ≤ ‖w‖ ^ 2 * ‖p‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm w p) 2
  rw [norm_add_sq_real, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  linarith only [h, hw, sq_nonneg ⟪v, p⟫, sq_nonneg ‖p‖]

/-- The even increment with the length-defect coefficient retained for (G13). -/
theorem self_g_thirteen_even {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (hx : ∀ i, 0.10 ≤ x i ∧ x i ≤ 1.754) :
    let V := normalizedHarmonic u
    let W := corrMap u e (sevenTest 0.030 x)
    let Pe := fun A : 𝔼 →L[ℝ] 𝔼 =>
      ∫ ξ, (‖A ξ‖ ^ 2 * ‖evenPart u ξ‖ ^ 2 - ⟪A ξ, evenPart u ξ⟫ ^ 2) ∂μ
    0.2008125 * (∫ ξ, (1 - ‖V ξ‖ ^ 2) * ‖evenPart u ξ‖ ^ 2 ∂μ) -
        0.201 * (∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂μ) - 0.754 * evenContractionMass u ≤
      26.25 * 0.425 * (Pe ((0.60 : ℝ) • V + W) - Pe ((0.60 : ℝ) • V)) := by
  intro V W Pe
  have hx' (i) : 0 < x i := lt_of_lt_of_le (by norm_num) (hx i).1
  have hb (i) : 0 ≤ (sevenTest 0.030 x).p i + 0.015 ∧
      (sevenTest 0.030 x).p i + 0.015 ≤ 0.285 := by
    simp only [sevenTest]
    constructor <;> linarith only [one_div_le_one_div_of_le (hx' i) (hx i).2,
      one_div_le_one_div_of_le (by norm_num) (hx i).1]
  have cp := continuous_evenPart_sphere hu
  have ca (A : 𝔼 →L[ℝ] 𝔼) : Continuous fun ξ : 𝕊 => A ξ :=
    A.continuous.comp continuous_subtype_val
  have ia (A : 𝔼 →L[ℝ] 𝔼) : Integrable (fun ξ : 𝕊 =>
      ‖A ξ‖ ^ 2 * ‖evenPart u ξ‖ ^ 2 - ⟪A ξ, evenPart u ξ⟫ ^ 2) μ :=
    integrable_sphere_of_continuous 6 _
      ((((ca A).norm.pow 2).mul (cp.norm.pow 2)).sub (((ca A).inner cp).pow 2))
  have ib : Integrable (fun ξ : 𝕊 => (1 - ‖V ξ‖ ^ 2) * ‖evenPart u ξ‖ ^ 2) μ :=
    integrable_sphere_of_continuous 6 _
      ((continuous_const.sub ((ca V).norm.pow 2)).mul (cp.norm.pow 2))
  have ip : Integrable (fun ξ : 𝕊 => ‖evenPart u ξ‖ ^ 2) μ :=
    integrable_sphere_of_continuous 6 _ (cp.norm.pow 2)
  have ic : Integrable (fun ξ : 𝕊 => ⟪V ξ, evenPart u ξ⟫ ^ 2) μ :=
    integrable_sphere_of_continuous 6 _ (((ca V).inner cp).pow 2)
  have i₁ : Integrable (fun ξ : 𝕊 => 0.2008125 * ((1 - ‖V ξ‖ ^ 2) * ‖evenPart u ξ‖ ^ 2) -
      0.201 * ‖evenPart u ξ‖ ^ 2) μ := (ib.const_mul 0.2008125).sub (ip.const_mul 0.201)
  have hmass : evenContractionMass u = ∫ ξ, ⟪V ξ, evenPart u ξ⟫ ^ 2 ∂μ := rfl
  unfold Pe
  rw [hmass]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (ib.const_mul _) (ip.const_mul _), ← integral_sub i₁ (ic.const_mul _),
    ← integral_sub (ia _) (ia _), ← integral_const_mul]
  refine integral_mono (i₁.sub (ic.const_mul _)) (((ia _).sub (ia _)).const_mul _) fun ξ => ?_
  exact g_thirteen_even_point (V ξ) (W ξ) (evenPart u ξ)
    (self_stress_exterior hF hs hx' (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (0 : ℝ) ≤ 0.015) (by norm_num : (0 : ℝ) < 0.285) hb ξ.2 (evenPart u ξ))

end HarmonicMap
