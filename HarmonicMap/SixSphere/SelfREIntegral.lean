module

public import HarmonicMap.SixSphere.SelfREDiagonal

/-!
# The integral form of (RE1)

III.3A.2, `main.tex` lines 11922–11944. The first test vanishes
by the unit-length condition. Skew symmetry annihilates the
Laplacian pairing pointwise by the harmonic map equation.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace Laplacian

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem re_skew_zero (δ a y : Fin 6 → ℝ) :
    (∑ r, (∑ i, (δ r - δ i) * a r * a i * y i) * y r) = 0 := by
  simp only [sum_mul]
  apply CharZero.eq_neg_self_iff.mp
  simp only [← sum_neg_distrib]
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun r _ => sum_congr rfl fun i _ => ?_
  ring

/-- **(RE1)** for the original harmonic map. -/
theorem self_re_integral {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (hs : 0 < firstHarmonicMass u)
    (hl : x (Fin.last 6) ≤ 0.10) :
    let δ := fun i : Fin 6 => x i.castSucc - (7 - x (Fin.last 6)) / 6
    let Ξ := fun ξ : 𝔼 => 11.5 * (⟪ξ, e (Fin.last 6)⟫ ^ 2 - 1 / 7) -
      18 * ∑ i : Fin 6, δ i * ⟪ξ, e i.castSucc⟫ ^ 2
    let a := fun (ξ : 𝔼) (i : Fin 6) => ⟪ξ, e i.castSucc⟫
    let L := fun (ξ z : 𝔼) => ∑ r : Fin 6, (∑ i : Fin 6,
      (δ r - δ i) * a ξ r * a ξ i * ⟪z, f i.castSucc⟫) • f r.castSucc
    (-(∫ ξ : 𝕊, Ξ ξ * ‖u ξ‖ ^ 2 ∂μ) -
      16 / 9 * (∫ ξ : 𝕊, ⟪Δ (homExt u) (ξ : 𝔼), L ξ (u ξ)⟫ ∂μ) = 0) := by
  intro δ Ξ a L
  have h₁ : (∫ ξ : 𝕊, Ξ ξ * ‖u ξ‖ ^ 2 ∂μ) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) (self_re_diagonal hF hs hl).1
    refine Filter.Eventually.of_forall fun ξ => ?_
    dsimp only
    rw [mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2), one_pow, mul_one]
  have h₂ (ξ : 𝕊) : ⟪Δ (homExt u) (ξ : 𝔼), L ξ (u ξ)⟫ = 0 := by
    have hξ := mem_sphere_zero_iff_norm.mp ξ.2
    have h := hharm ξ ξ.2
    rw [show homExt u (ξ : 𝔼) = u ξ by simp only [homExt, hξ, inv_one, one_smul],
      ← eq_neg_iff_add_eq_zero] at h
    rw [h, inner_neg_left, real_inner_smul_left, neg_eq_zero]
    refine mul_eq_zero_of_right _ ?_
    simp only [L, inner_sum, real_inner_smul_right]
    exact re_skew_zero δ (a ξ) fun i => ⟪u ξ, f i.castSucc⟫
  simp only [h₁, h₂, integral_zero, neg_zero, mul_zero, sub_zero]

end HarmonicMap
