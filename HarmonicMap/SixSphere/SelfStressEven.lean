module

public import HarmonicMap.SixSphere.SelfStressExterior
public import HarmonicMap.Defs.SixSphereExterior
import HarmonicMap.SixSphere.EvenOddPart

/-!
# The even exterior increment in the two full stress rows

In `main.tex` III.1.16, lines 8263–8289, discard the nonnegative
exterior square of the correction. Integrate the remaining weighted
cross term with the length defect coefficient kept exact.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))
local notation "𝕊" => sphere (0 : 𝔼) 1

private theorem stress_even_point (v w p : 𝔼) {β τ ε η P c' cD cP : ℝ}
    (hβ : 0 ≤ β) (hc : c' = 31.5 * β * ((1 - η) * τ + η * ε))
    (hD : 31.5 * β * (P / (4 * η) - ε) ≤ cD) (hP : 31.5 * β * (η * ε) ≤ cP)
    (h : ⟪v, p⟫ * ⟪w, p⟫ - ⟪v, w⟫ * ‖p‖ ^ 2 ≤
      (P / (4 * η) - ε) * ⟪v, p⟫ ^ 2 +
        (η * ε - ((1 - η) * τ + η * ε) * (1 - ‖v‖ ^ 2)) * ‖p‖ ^ 2) :
    c' * ((1 - ‖v‖ ^ 2) * ‖p‖ ^ 2) - cP * ‖p‖ ^ 2 - cD * ⟪v, p⟫ ^ 2 ≤
      26.25 * β * ((‖(0.60 : ℝ) • v + w‖ ^ 2 * ‖p‖ ^ 2 -
        ⟪(0.60 : ℝ) • v + w, p⟫ ^ 2) -
        (‖(0.60 : ℝ) • v‖ ^ 2 * ‖p‖ ^ 2 - ⟪(0.60 : ℝ) • v, p⟫ ^ 2)) := by
  have hw : ⟪w, p⟫ ^ 2 ≤ ‖w‖ ^ 2 * ‖p‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm w p) 2
  rw [hc, norm_add_sq_real, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  linarith only [mul_le_mul_of_nonneg_left h hβ, mul_le_mul_of_nonneg_left hw hβ,
    mul_le_mul_of_nonneg_right hD (sq_nonneg ⟪v, p⟫),
    mul_le_mul_of_nonneg_right hP (sq_nonneg ‖p‖)]

/-- Lower bound on the even exterior increment for both seven-axis stress tests. -/
theorem self_stress_even {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (hx : ∀ i, 0 < x i) {β τ ε c' cD cP : ℝ}
    (hrow : (β = 0.425 ∧ τ = 0.030 ∧ ε = 0.015 ∧ c' = 0.240975 ∧ cD = 0.522 ∧ cP = 0.161 ∧
        ∀ i, 0.16 ≤ x i ∧ x i ≤ 1.89) ∨
      (β = 0.48 ∧ τ = 0.0475 ∧ ε = 0.020 ∧ c' = 0.3024 ∧ cD = 0.182 ∧ cP = 0.303 ∧
        ∀ i, 0.307 ≤ x i ∧ x i ≤ 1.693)) :
    let V := normalizedHarmonic u
    let W := corrMap u e (sevenTest τ x)
    let Pe := fun A : 𝔼 →L[ℝ] 𝔼 =>
      ∫ ξ, (‖A ξ‖ ^ 2 * ‖evenPart u ξ‖ ^ 2 - ⟪A ξ, evenPart u ξ⟫ ^ 2) ∂μ
    c' * (∫ ξ, (1 - ‖V ξ‖ ^ 2) * ‖evenPart u ξ‖ ^ 2 ∂μ) -
        cP * (∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂μ) - cD * evenContractionMass u ≤
      26.25 * β * (Pe ((0.60 : ℝ) • V + W) - Pe ((0.60 : ℝ) • V)) := by
  intro V W Pe
  obtain ⟨η, P, hβ, hη, hε, hP, hc, hd, hp, hb⟩ : ∃ η P : ℝ,
      0 ≤ β ∧ 0 < η ∧ 0 ≤ ε ∧ 0 < P ∧ c' = 31.5 * β * ((1 - η) * τ + η * ε) ∧
      31.5 * β * (P / (4 * η) - ε) ≤ cD ∧ 31.5 * β * (η * ε) ≤ cP ∧
      ∀ i, 0 ≤ (sevenTest τ x).p i + ε ∧ (sevenTest τ x).p i + ε ≤ P := by
    rcases hrow with ⟨rfl, rfl, rfl, rfl, rfl, rfl, h⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, h⟩
    · refine ⟨0.80, 0.1725, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num, by norm_num, fun i => ?_⟩
      simp only [sevenTest]
      constructor <;> linarith only [one_div_le_one_div_of_le (hx i) (h i).2,
        one_div_le_one_div_of_le (by norm_num) (h i).1]
    · refine ⟨1, 0.128, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num, by norm_num, fun i => ?_⟩
      simp only [sevenTest]
      constructor <;> linarith only [one_div_le_one_div_of_le (hx i) (h i).2,
        one_div_le_one_div_of_le (by norm_num) (h i).1]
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
  have i₁ : Integrable (fun ξ : 𝕊 => c' * ((1 - ‖V ξ‖ ^ 2) * ‖evenPart u ξ‖ ^ 2) -
      cP * ‖evenPart u ξ‖ ^ 2) μ := (ib.const_mul c').sub (ip.const_mul cP)
  have hmass : evenContractionMass u = ∫ ξ, ⟪V ξ, evenPart u ξ⟫ ^ 2 ∂μ := rfl
  unfold Pe
  rw [hmass]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (ib.const_mul _) (ip.const_mul _), ← integral_sub i₁ (ic.const_mul _),
    ← integral_sub (ia _) (ia _), ← integral_const_mul]
  refine integral_mono (i₁.sub (ic.const_mul _)) (((ia _).sub (ia _)).const_mul _) fun ξ => ?_
  exact stress_even_point (V ξ) (W ξ) (evenPart u ξ) hβ hc hd hp
    (self_stress_exterior hF hs hx hη hε hP hb ξ.2 (evenPart u ξ))

end HarmonicMap
