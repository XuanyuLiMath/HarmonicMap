module

public import HarmonicMap.SixSphere.SelfFOThree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Odd averages in all strong coordinates

III.5D.4 of `main.tex`. Sum (FO3) over the strong target frame and
commute the finite sum with the weighted zonal series.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The odd average in the Euclidean strong target. -/
theorem self_fo_vector (a : 𝔼) (ha : ‖a‖ = 1) {F D : ℝ → 𝔽}
    (hF : ∀ i, ContinuousOn (fun t => F t i) (Icc (-1) 1))
    (hD : ∀ i, ContinuousOn (fun t => D t i) (Icc (-1) 1))
    (he : ∀ i, ∀ t ∈ Icc (-1) 1, F (-t) i = -F t i)
    (hd : ∀ i, ∀ t ∈ Ioo (-1) 1, HasDerivAt (fun z => F z i) (D t i / (1 - t ^ 2)) t)
    {g τ p A χ : ℝ} (hg : 0 ≤ g) (hτ : τ ≤ g) (hp : p ^ 2 ≤ 1)
    (hA : g + 0.05 + 0.075 * p ^ 2 ≤ A) (hχ : 2.6 * χ ≤ selfXOQ g + 0.27) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let o := fun j => WithLp.toLp 2 (fun i : Fin 6 => selfZonalCoeff ν (fun t => F t i) j)
    let W := fun k => selfFOWeight (2 * k + 3) * ‖o (2 * k + 3)‖ ^ 2
    let V := fun t => (6.3536 + 1.14 * s t) * ‖D t‖ ^ 2 + selfFEPotential t * ‖F t‖ ^ 2
    let c := fun t => 1 + 6 * s t + 0.09 + 2 * t ^ 2 + 2.6 * χ +
      (3.26 + 5.76 * p ^ 2) * s t + selfFOH g
    let C := fun t => c t * ‖F t‖ ^ 2
    (∀ i, (∫ t, t * F t i ∂ν) = 0) →
    Summable W ∧ Integrable V ν ∧ Integrable C ν ∧
      (∫ t, C t ∂ν) + (0.84 + 0.38 * τ) * ‖o 3‖ ^ 2 ≤ (∫ t, V t ∂ν) + A * ∑' k, W k := by
  intro ν s o W V c C h₀
  let w := fun (i : Fin 6) k => selfFOWeight (2 * k + 3) * o (2 * k + 3) i ^ 2
  let v := fun (i : Fin 6) t =>
    (6.3536 + 1.14 * s t) * D t i ^ 2 + selfFEPotential t * F t i ^ 2
  let u := fun (i : Fin 6) t => c t * F t i ^ 2
  have h (i : Fin 6) : Summable (w i) ∧ Integrable (v i) ν ∧ Integrable (u i) ν ∧
      (∫ t, u i t ∂ν) + (0.84 + 0.38 * τ) * o 3 i ^ 2 ≤
        (∫ t, v i t ∂ν) + A * ∑' k, w i k :=
    self_fo_three a ha (hF i) (hD i) (he i) (hd i) hg hτ hp hA hχ (h₀ i)
  have hw : HasSum W (∑ i, ∑' k, w i k) := by
    refine (hasSum_sum (s := Finset.univ) fun i _ => (h i).1.hasSum).congr_fun fun k => ?_
    simp only [W, w, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  have hv : V = fun t => ∑ i, v i t := by
    funext t
    simp only [V, v, EuclideanSpace.real_norm_sq_eq, Finset.sum_add_distrib, Finset.mul_sum]
  have hu : C = fun t => ∑ i, u i t := by
    funext t
    simp only [C, u, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  rw [hv, hu]
  refine ⟨hw.summable, integrable_finsetSum _ fun i _ => (h i).2.1,
    integrable_finsetSum _ fun i _ => (h i).2.2.1, ?_⟩
  rw [hw.tsum_eq, integral_finsetSum _ fun i _ => (h i).2.2.1,
    integral_finsetSum _ fun i _ => (h i).2.1, EuclideanSpace.real_norm_sq_eq]
  simpa only [Finset.sum_add_distrib, Finset.mul_sum] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ => (h i).2.2.2

end HarmonicMap
