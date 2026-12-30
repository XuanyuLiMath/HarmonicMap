module

public import HarmonicMap.SixSphere.SelfAWThreeSlice
public import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-!
# Integrating the quadratic angular interaction

III.4C.2–3, (4C.3) of `main.tex`. The original and centered quadratic
averages are continuous up to the poles. Their difference represents
the interaction of the mean with the second harmonic.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ
local notation "𝕂" => Set.prod (Icc (-1 : ℝ) 1) (univ : Set 𝕋)

private theorem aw_three_average (g : ℝ → 𝕋 → ℝ) (hg : ContinuousOn g.uncurry 𝕂) :
    ContinuousOn (fun z => ∫ η, g z η ∂σ) (Icc (-1) 1) := by
  let J := Icc (-1 : ℝ) 1
  let G := fun (t : J) (η : 𝕋) => g t η
  have hc : Continuous G.uncurry :=
    hg.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun q => ⟨q.1.property, mem_univ _⟩)
  have h := continuous_parametric_integral_of_continuous («μ» := σ) hc isCompact_univ
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous fun t : J => ∫ η, G t η ∂σ
  simpa only [setIntegral_univ] using h

/-- The signed height integral splits into the centered square and the mean pairing. -/
theorem self_aw_three_profiles (a : 𝔼) (ha : ‖a‖ = 1) (T : 𝕄) (hs : Tᵀ = T)
    (ht : T.trace = 0) {y : ℝ → 𝕋 → ℝ} (hy : ContinuousOn y.uncurry 𝕂) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let Θ := fun η : 𝕋 => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫
    let ψ := harmonicProj 5 2 Θ
    let Y := fun z => ∫ η, y z η ∂σ
    let k := 54 * ‖T‖
    let θ := NormedSpace.normalize ψ
    let L := fun z => 54 * r z * (∫ η, Θ η * y z η ^ 2 ∂σ)
    let C := fun z => 54 * r z * (∫ η, Θ η * (y z η - Y z) ^ 2 ∂σ)
    let D := fun z => 2 * r z * (k * Y z * ⟪θ, harmonicProj 5 2 (y z)⟫)
    Integrable L ν ∧ Integrable C ν ∧ Integrable D ν ∧
      (∫ z, L z ∂ν) = (∫ z, C z ∂ν) + ∫ z, D z ∂ν := by
  intro ν r Θ ψ Y k θ L C D
  have hΘ : Continuous Θ := continuous_const.mul (continuous_subtype_val.inner
    ((Matrix.toEuclideanLin T).continuous_of_finiteDimensional.comp continuous_subtype_val))
  have cΘ : ContinuousOn (fun q : ℝ × 𝕋 => Θ q.2) 𝕂 := (hΘ.comp continuous_snd).continuousOn
  have cY : ContinuousOn (fun q : ℝ × 𝕋 => Y q.1) 𝕂 :=
    (aw_three_average y hy).comp continuous_fst.continuousOn fun _ hq => hq.1
  have cr : ContinuousOn (fun z => 54 * r z) (Icc (-1) 1) :=
    continuousOn_const.mul (continuousOn_const.sub (continuousOn_id.pow 2)).sqrt
  have iL : Integrable L ν := self_pair_integrable a ha (cr.mul
    (aw_three_average (fun z η => Θ η * y z η ^ 2) (cΘ.mul (hy.pow 2))))
  have iC : Integrable C ν := self_pair_integrable a ha (cr.mul
    (aw_three_average (fun z η => Θ η * (y z η - Y z) ^ 2) (cΘ.mul ((hy.sub cY).pow 2))))
  have he : L =ᵐ[ν] fun z => C z + D z := by
    filter_upwards [(self_angular_poles a ha).1] with z hz
    have hz' : z ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith only [hz], by nlinarith only [hz]⟩
    have cy : Continuous (y z) :=
      hy.comp_continuous (continuous_const.prodMk continuous_id) (fun η => ⟨hz', mem_univ η⟩)
    exact self_aw_three_slice_scaled T hs ht cy (r z)
  have iD : Integrable D ν := by
    refine (iL.sub iC).congr ?_
    filter_upwards [he] with z hz
    change L z - C z = D z
    rw [hz, add_sub_cancel_left]
  exact ⟨iL, iC, iD, (integral_congr_ae he).trans (integral_add iC iD)⟩

end HarmonicMap
