module

public import HarmonicMap.Defs.Harmonics
public import HarmonicMap.SixSphere.SelfWDRadialSix
import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfWRBessel
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The ordinary radial gap in angular degree two

III.4E.3, `main.tex` lines 15336–15350. Apply the scalar gap to each
coordinate of an orthonormal basis of the angular harmonic space.
Parseval recovers the mass and the radial energy.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (5 + 1))))

private theorem wd_six_subspace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → E}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hm : ∀ t, f t ∈ V) (hm' : ∀ t, D t ∈ V) (h₀ : f 0 = 0)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f ((1 - t ^ 2)⁻¹ • D t) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    6 * (∫ t, ‖f t‖ ^ 2 ∂ν) ≤ ∫ t, ‖D t‖ ^ 2 / (1 - t ^ 2) ∂ν := by
  intro ν
  let e := stdOrthonormalBasis ℝ V
  have hs (x : E) (hx : x ∈ V) : ‖x‖ ^ 2 = ∑ i, ⟪x, (e i : E)⟫ ^ 2 :=
    (e.sum_sq_inner_left ⟨x, hx⟩).symm
  have cF (w : E) : ContinuousOn (fun t => ⟪f t, w⟫) (Icc (-1) 1) :=
    hf.inner (𝕜 := ℝ) continuousOn_const
  have cG (w : E) : ContinuousOn (fun t => ⟪D t, w⟫) (Icc (-1) 1) :=
    hD.inner (𝕜 := ℝ) continuousOn_const
  have iF (w : E) : Integrable (fun t => ⟪f t, w⟫ ^ 2) ν :=
    self_pair_integrable a ha ((cF w).pow 2)
  have iG (w : E) : Integrable (fun t => ⟪D t, w⟫ ^ 2 / (1 - t ^ 2)) ν :=
    self_wr_energy_integrable a ha (cG w)
  have dF (w : E) (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt (fun z => ⟪f z, w⟫) (⟪D t, w⟫ / (1 - t ^ 2)) t := by
    refine ((hd t ht).inner ℝ (hasDerivAt_const t w)).congr_deriv ?_
    rw [inner_zero_right, zero_add, real_inner_smul_left, div_eq_inv_mul]
  simp_rw [fun t => hs (f t) (hm t), fun t => hs (D t) (hm' t), Finset.sum_div]
  rw [integral_finsetSum _ (fun i _ => iF (e i)),
    integral_finsetSum _ (fun i _ => iG (e i)), Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    self_wd_radial_six_height a ha (cF (e i)) (cG (e i)) (by simp [h₀]) (dF (e i))

/-- The degree-two profile vanishing on the equator gains six from the radial derivative. -/
theorem self_wd_six_coordinates (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → 𝓛}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hm : ∀ t, f t ∈ sphericalHarmonic 5 2) (hm' : ∀ t, D t ∈ sphericalHarmonic 5 2)
    (h₀ : f 0 = 0) (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f ((1 - t ^ 2)⁻¹ • D t) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    6 * (∫ t, ‖f t‖ ^ 2 ∂ν) ≤ ∫ t, ‖D t‖ ^ 2 / (1 - t ^ 2) ∂ν :=
  wd_six_subspace (sphericalHarmonic 5 2) a ha hf hD hm hm' h₀ hd

end HarmonicMap
