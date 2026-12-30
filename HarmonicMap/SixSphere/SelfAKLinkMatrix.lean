module

public import HarmonicMap.SixSphere.SelfPairLink
public import Mathlib.Analysis.Matrix.Normed
import HarmonicMap.SixSphere.SelfAdjacentContinuous
import HarmonicMap.SixSphere.SelfAWMean
import HarmonicMap.SixSphere.SelfWHSixLift
import HarmonicMap.Sphere.ParityParts
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Ring

/-!
# First angular coefficients along the meridian

III.5A.1 of `main.tex`, lines 16321–16340. Pair the first angular
projection with each coordinate to recover the raw matrix multiplying
the angular vector. The same map recovers its weighted derivative.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓗" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem ak_link_coordinates :
    ∃ K : (Fin 6 → 𝓗) →L[ℝ] 𝕄, ∀ g : Fin 6 → 𝕋 → ℝ, (∀ i, Continuous (g i)) →
      Matrix.of (fun i j : Fin 6 => 6 * ∫ η, g i η * (η : 𝔽) j ∂σ) =
        K (fun i => harmonicProj 5 1 (g i)) := by
  let v := fun j : Fin 6 => (EuclideanSpace.single j 1 : 𝔽)
  let w := fun j => harmonicProj 5 1 (fun η : 𝕋 => (⟪(η : 𝔽), v j⟫ : ℝ))
  let K : (Fin 6 → 𝓗) →L[ℝ] 𝕄 :=
    { toFun := fun x => Matrix.of (fun i j => 6 * ⟪x i, w j⟫)
      map_add' := by
        intro x y
        ext i j
        simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply, inner_add_left, mul_add]
      map_smul' := by
        intro t x
        ext i j
        simp only [Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, RingHom.id_apply,
          real_inner_smul_left, smul_eq_mul]
        ring
      cont := continuous_matrix fun i j =>
        continuous_const.mul ((continuous_apply i).inner (𝕜 := ℝ) continuous_const) }
  refine ⟨K, fun g hg => ?_⟩
  ext i j
  change 6 * _ = 6 * ⟪harmonicProj 5 1 (g i), w j⟫
  have hm : MemLp (g i) 2 σ := memLp_of_continuous_sphere (hg i)
  have hw : w j ∈ sphericalHarmonic 5 1 := (self_wh_six_lift (v j)).1
  have he : ⇑(w j) =ᵐ[σ] fun η => (η : 𝔽) j := by
    refine (self_wh_six_lift (v j)).2.1.trans (Filter.Eventually.of_forall fun η => ?_)
    simp only [v, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  rw [harmonicProj_of_ae_eq hm.coeFn_toLp.symm, Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hw, inner_eq_integral_of_aeeq _ _ hm.coeFn_toLp he]

private theorem ak_link_transport (K : (Fin 6 → 𝓗) →L[ℝ] 𝕄)
    (x X : ℝ → Fin 6 → 𝓗) (M D : ℝ → 𝕄)
    (hM : ∀ z ∈ Icc (-1 : ℝ) 1, M z = K (x z))
    (hD : ∀ z ∈ Icc (-1 : ℝ) 1, D z = K (X z))
    (hx : ContinuousOn x (Icc (-1) 1) ∧ ContinuousOn X (Icc (-1) 1) ∧
      ∀ z ∈ Ioo (-1 : ℝ) 1, HasDerivAt x ((1 - z ^ 2)⁻¹ • X z) z) :
    ContinuousOn M (Icc (-1) 1) ∧ ContinuousOn D (Icc (-1) 1) ∧
      ∀ z ∈ Ioo (-1 : ℝ) 1, HasDerivAt M ((1 - z ^ 2)⁻¹ • D z) z := by
  obtain ⟨cx, cX, dx⟩ := hx
  refine ⟨(K.continuous.comp_continuousOn cx).congr hM,
    (K.continuous.comp_continuousOn cX).congr hD, fun z hz => ?_⟩
  rw [hD z (Ioo_subset_Icc_self hz), ← map_smul]
  refine (K.hasFDerivAt.comp_hasDerivAt z (dx z hz)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht
  exact hM t (Ioo_subset_Icc_self ht)

/-- The raw angular matrix and its weighted meridian derivative are continuous up to the poles. -/
theorem self_ak_link_matrix {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼) (h : ∀ w, ⟪B w, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (f : Fin 6 → 𝔼) :
    let F := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let M := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (F z η), f i⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let D := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      ⟪conformalField u a (F z η), f i⟫ * (η : 𝔽) j ∂σ)
    ContinuousOn M (Icc (-1) 1) ∧ ContinuousOn D (Icc (-1) 1) ∧
      ∀ z ∈ Ioo (-1 : ℝ) 1, HasDerivAt M ((1 - z ^ 2)⁻¹ • D z) z := by
  intro F M D
  let g := fun z i (η : 𝕋) => (⟪u (F z η), f i⟫ : ℝ) - (η : 𝔽) i
  let d := fun z i (η : 𝕋) => (⟪conformalField u a (F z η), f i⟫ : ℝ)
  let x := fun z i => harmonicProj 5 1 (g z i)
  let X := fun z i => harmonicProj 5 1 (d z i)
  obtain ⟨K, hK⟩ := ak_link_coordinates
  obtain ⟨cu, cd, -⟩ := self_adjacent_continuous hu B a h ha
  have hM (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) : M z = K (x z) := by
    refine hK (g z) (fun i => ?_)
    have c : Continuous (fun η : 𝕋 => u (F z η)) :=
      self_aw_slice (g := fun t η => u (F t η)) cu hz
    exact (c.inner (𝕜 := ℝ) (continuous_const (y := f i))).sub
      ((EuclideanSpace.proj i : 𝔽 →L[ℝ] ℝ).continuous.comp continuous_subtype_val)
  have hD (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) : D z = K (X z) := by
    refine hK (d z) (fun i => ?_)
    have c : Continuous (fun η : 𝕋 => conformalField u a (F z η)) :=
      self_aw_slice (g := fun t η => conformalField u a (F t η)) cd hz
    exact c.inner (𝕜 := ℝ) (continuous_const (y := f i))
  exact ak_link_transport K x X M D hM hD (self_pair_link hu B a h ha f 1)

end HarmonicMap
