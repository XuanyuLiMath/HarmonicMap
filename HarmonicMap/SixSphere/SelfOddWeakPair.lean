module

public import HarmonicMap.SixSphere.SelfOddTriple
import HarmonicMap.Analysis.L2Parseval
import HarmonicMap.Sphere.QuadraticMoment

/-!
# Pairing the weak target with a cubic

III.3B.4, `main.tex` lines 12372–12422. The linear part of (RE3)
vanishes against the degree-three input. The remaining terms are
signed triple moments with two equal indices.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ
local notation "z₇" => Fin.last 6

/-- The signed contribution of the weak cubic in terms of the three lowered indices. -/
theorem self_odd_weak_pair (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (δ : Fin 6 → ℝ)
    {α : ℝ} {P φ : 𝓛}
    (hp : ⇑P =ᵐ[μ] fun ξ => α * (11.5 * ⟪(ξ : 𝔼), e z₇⟫ *
      (⟪(ξ : 𝔼), e z₇⟫ ^ 2 - 1 / 3) -
      18 * ⟪(ξ : 𝔼), e z₇⟫ * (∑ i : Fin 6, δ i * ⟪(ξ : 𝔼), e i.castSucc⟫ ^ 2)))
    (hφ : φ ∈ sphericalHarmonic 6 3) :
    let t := fun i => ∫ ξ, ⟪(ξ : 𝔼), e i⟫ * ⟪(ξ : 𝔼), e i⟫ * ⟪(ξ : 𝔼), e z₇⟫ * φ ξ ∂μ
    ⟪P, φ⟫ = α * (11.5 * t z₇ - 18 * ∑ i : Fin 6, δ i * t i.castSucc) := by
  intro t
  let x := fun i (ξ : 𝕊) => (⟪(ξ : 𝔼), e i⟫ : ℝ)
  let f := fun i (ξ : 𝕊) => x i ξ * x i ξ * x z₇ ξ * φ ξ
  let l := fun ξ : 𝕊 => x z₇ ξ * φ ξ
  have im (g : 𝕊 → ℝ) (hg : Continuous g) : Integrable (fun ξ => g ξ * φ ξ) μ := by
    have hm : MemLp g 2 μ := hg.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact hm.integrable_mul (Lp.memLp φ)
  have ix (i) : Continuous (x i) := continuous_subtype_val.inner continuous_const
  have hf (i) : Integrable (f i) μ :=
    im _ (((ix i).mul (ix i)).mul (ix z₇))
  have hl : Integrable l μ := im _ (ix z₇)
  have hi (i : Fin 6) (_ : i ∈ univ) : Integrable (fun ξ => δ i * f i.castSucc ξ) μ :=
    (hf i.castSucc).const_mul (δ i)
  have hz : (∫ ξ, l ξ ∂μ) = 0 := self_odd_linear_zero e hφ z₇
  calc
    _ = ∫ ξ, α * (11.5 * (f z₇ ξ - (1 / 3) * l ξ) -
        18 * (∑ i : Fin 6, δ i * f i.castSucc ξ)) ∂μ := by
      rw [inner_eq_integral_of_aeeq P φ hp Filter.EventuallyEq.rfl]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      have he : (∑ i : Fin 6, δ i * f i.castSucc ξ) =
          (∑ i : Fin 6, δ i * x i.castSucc ξ ^ 2) * x z₇ ξ * φ ξ := by
        rw [sum_mul, sum_mul]
        exact sum_congr rfl fun i _ => by unfold f; ring
      dsimp only
      rw [he]
      unfold f l x
      ring
    _ = _ := by
      have ic : Integrable (fun ξ => f z₇ ξ - (1 / 3) * l ξ) μ :=
        (hf z₇).sub (hl.const_mul (1 / 3))
      rw [integral_const_mul, integral_sub (ic.const_mul 11.5)
          ((integrable_finsetSum _ hi).const_mul 18),
        integral_const_mul, integral_sub (hf z₇) (hl.const_mul (1 / 3)), integral_const_mul,
        hz, mul_zero, sub_zero, integral_const_mul, integral_finsetSum _ hi]
      simp only [integral_const_mul, t, f, x]

end HarmonicMap
