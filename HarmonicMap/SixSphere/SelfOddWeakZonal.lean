module

public import HarmonicMap.SixSphere.SelfOddTriple
public import HarmonicMap.SixSphere.SelfZonalBasic
import HarmonicMap.Sphere.QuadraticMoment
import Mathlib.Tactic.LinearCombination

/-!
# The weak zonal cubic mass

III.3B.4, `main.tex` lines 12372–12422. The normalized third zonal
mode is a multiple of the cube of height minus one third of height.
The linear term vanishes on the cubic input.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

private theorem odd_zonal_three (t : ℝ) :
    selfZonalC 0 * selfZonalC 1 * selfZonalC 2 * selfZonal 3 t = t ^ 3 - t / 3 := by
  have hs : selfZonalC 0 ^ 2 + selfZonalC 1 ^ 2 = 1 / 3 := by
    rw [self_zonal_c_sq, self_zonal_c_sq]
    norm_num
  have h₀ := self_zonal_step 0 t
  have h₁ := self_zonal_step 1 t
  have h₂ := self_zonal_step 2 t
  have hz : selfZonal 0 t = 1 := by rw [selfZonal]
  norm_num only [selfZonalLower, Nat.reduceAdd, Nat.reduceSub, zero_mul, add_zero,
    hz, mul_one] at h₀ h₁ h₂
  linear_combination (selfZonalC 1 ^ 2 - t ^ 2) * h₀ - t * selfZonalC 0 * h₁ -
    selfZonalC 0 * selfZonalC 1 * h₂ - t * hs

/-- The normalized degree-three zonal moment gives the angular-zero mass in (RE7). -/
theorem self_odd_weak_zonal (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 3) :
    let L := Fin.last 6
    let a := e L
    let z := dirStep 6 0 a (dirStep 6 1 a (dirStep 6 2 a φ))
    693 / 4 * ‖z‖ ^ 2 = (∫ ξ, selfZonal 3 ⟪(ξ : 𝔼), a⟫ * φ ξ ∂μ) ^ 2 := by
  intro L a z
  let x := fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ)
  let f := fun ξ : 𝕊 => x ξ * x ξ * x ξ * φ ξ
  let l := fun ξ : 𝕊 => x ξ * φ ξ
  let c := selfZonalC 0 * selfZonalC 1 * selfZonalC 2
  have hc : c ^ 2 = 4 / 693 := by
    unfold c
    rw [mul_pow, mul_pow, self_zonal_c_sq, self_zonal_c_sq, self_zonal_c_sq]
    norm_num
  have hx : Continuous x := continuous_subtype_val.inner continuous_const
  have im (g : 𝕊 → ℝ) (hg : Continuous g) : Integrable (fun ξ => g ξ * φ ξ) μ := by
    have hm : MemLp g 2 μ := hg.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact hm.integrable_mul (Lp.memLp φ)
  have hf : Integrable f μ := im _ ((hx.mul hx).mul hx)
  have hl : Integrable l μ := im _ hx
  have hz : (∫ ξ, l ξ ∂μ) = 0 := self_odd_linear_zero e hφ L
  have hn : ‖z‖ ^ 2 = (∫ ξ, f ξ ∂μ) ^ 2 := (self_odd_triple e hφ L L L).2
  have he : c * (∫ ξ, selfZonal 3 (x ξ) * φ ξ ∂μ) = ∫ ξ, f ξ ∂μ := by
    calc
      _ = ∫ ξ, f ξ - (1 / 3) * l ξ ∂μ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        dsimp only [c, f, l]
        rw [← mul_assoc, odd_zonal_three]
        ring
      _ = _ := by rw [integral_sub hf (hl.const_mul (1 / 3)), integral_const_mul, hz,
                    mul_zero, sub_zero]
  rw [hn, ← he, mul_pow, hc]
  unfold x
  ring

end HarmonicMap
