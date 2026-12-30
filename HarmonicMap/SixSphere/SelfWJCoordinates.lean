module

public import HarmonicMap.Defs.Harmonics
public import HarmonicMap.SixSphere.SelfWJEquator
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Radial gap in the second angular harmonic space

III.4E.1, `main.tex` lines 15148–15153. Apply the scalar equator
estimate to each coordinate in an orthonormal basis. Finite-dimensional
Parseval restores both squared norms before integrating in height.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (5 + 1))))

private theorem wj_coordinate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → E}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f ((1 - t ^ 2)⁻¹ • D t) t) (w : E) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let g := fun t => ⟪(1 / 2 : ℝ) • (f t - f (-t)), w⟫ ^ 2
    let k := fun t => (selfWRBc + 1.14 * (1 - t ^ 2) + selfWRSigma / (1 - t ^ 2)) *
      ⟪D t, w⟫ ^ 2
    Integrable g ν ∧ Integrable k ν ∧ 36 * (∫ t, g t ∂ν) ≤ ∫ t, k t ∂ν := by
  intro ν g k
  let F := fun t => ⟪f t, w⟫
  let G := fun t => ⟪D t, w⟫
  have cF : ContinuousOn F (Icc (-1) 1) := hf.inner (𝕜 := ℝ) continuousOn_const
  have cG : ContinuousOn G (Icc (-1) 1) := hD.inner (𝕜 := ℝ) continuousOn_const
  have cr : ContinuousOn (fun t => F (-t)) (Icc (-1) 1) :=
    cF.comp continuousOn_id.neg fun _ ht => ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  have dF (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : HasDerivAt F (G t / (1 - t ^ 2)) t := by
    refine ((hd t ht).inner ℝ (hasDerivAt_const t w)).congr_deriv ?_
    rw [inner_zero_right, zero_add, real_inner_smul_left, div_eq_inv_mul]
  have eg : g = fun t => ((F t - F (-t)) / 2) ^ 2 := by
    funext t
    dsimp only [g, F]
    rw [real_inner_smul_left, inner_sub_left]
    ring
  have ek : k = fun t => (selfWRBc + 1.14 * (1 - t ^ 2)) * G t ^ 2 +
      selfWRSigma * (G t ^ 2 / (1 - t ^ 2)) := by
    funext t
    dsimp only [k, G]
    rw [add_mul, div_mul_eq_mul_div, mul_div_assoc]
  have iB : Integrable (fun t => (selfWRBc + 1.14 * (1 - t ^ 2)) * G t ^ 2) ν :=
    self_pair_integrable a ha (by fun_prop)
  rw [eg, ek]
  exact ⟨self_pair_integrable a ha (((cF.sub cr).div_const 2).pow 2),
    iB.add ((self_wr_energy_integrable a ha cG).const_mul selfWRSigma),
    self_wj_equator a ha cF cG dF⟩

private theorem wj_subspace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → E}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hm : ∀ t, f t ∈ V) (hm' : ∀ t, D t ∈ V)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f ((1 - t ^ 2)⁻¹ • D t) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    36 * (∫ t, ‖(1 / 2 : ℝ) • (f t - f (-t))‖ ^ 2 ∂ν) ≤
      ∫ t, (selfWRBc + 1.14 * (1 - t ^ 2) + selfWRSigma / (1 - t ^ 2)) * ‖D t‖ ^ 2 ∂ν := by
  intro ν
  let e := stdOrthonormalBasis ℝ V
  have hs (x : E) (hx : x ∈ V) : ‖x‖ ^ 2 = ∑ i, ⟪x, (e i : E)⟫ ^ 2 :=
    (e.sum_sq_inner_left ⟨x, hx⟩).symm
  have ho (t : ℝ) := hs ((1 / 2 : ℝ) • (f t - f (-t)))
    (V.smul_mem _ (V.sub_mem (hm t) (hm (-t))))
  have h (i : Fin (Module.finrank ℝ V)) := wj_coordinate a ha hf hD hd (e i : E)
  simp_rw [ho, fun t => hs (D t) (hm' t), Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => (h i).1), integral_finsetSum _ (fun i _ => (h i).2.1),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (h i).2.2

/-- The odd degree-two profile gains 36 from the radial energy. -/
theorem self_wj_coordinates (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → 𝓛}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hm : ∀ t, f t ∈ sphericalHarmonic 5 2) (hm' : ∀ t, D t ∈ sphericalHarmonic 5 2)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f ((1 - t ^ 2)⁻¹ • D t) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    36 * (∫ t, ‖(1 / 2 : ℝ) • (f t - f (-t))‖ ^ 2 ∂ν) ≤
      ∫ t, (selfWRBc + 1.14 * (1 - t ^ 2) + selfWRSigma / (1 - t ^ 2)) * ‖D t‖ ^ 2 ∂ν :=
  wj_subspace (sphericalHarmonic 5 2) a ha hf hD hm hm' hd

end HarmonicMap
