module

public import HarmonicMap.Defs.SelfWJ
public import HarmonicMap.SixSphere.SelfPairHTTwo
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The right derivative in the zero-to-one pairing

III.5E.2 of `main.tex`, (OC5). Apply (HT2) with zero shift to
transfer the derivative of the angular average to degree one.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓑" => (Fin 6 → Lp ℝ 2 (sphereMeasure 𝔽))

/-- The original pairing has the same integral as its right derivative form. -/
theorem self_oc_five_raw (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽)
    {x y X Y : ℝ → 𝓑}
    (hx : ContinuousOn x (Icc (-1) 1)) (hy : ContinuousOn y (Icc (-1) 1))
    (hX : ContinuousOn X (Icc (-1) 1)) (hY : ContinuousOn Y (Icc (-1) 1))
    (hdx : ∀ t ∈ Ioo (-1) 1, HasDerivAt x ((1 - t ^ 2)⁻¹ • X t) t)
    (hdy : ∀ t ∈ Ioo (-1) 1, HasDerivAt y ((1 - t ^ 2)⁻¹ • Y t) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let J := fun t => selfWJCoeffB (r t) • b + selfWJCoeffV (r t) • v
    let M := fun t => (51.8925 * r t - 4.7175 * r t ^ 3) • b +
      ((-298.03125) * r t + 27.09375 * r t ^ 3) • v
    let F := fun t => selfPairRaw 0 t (J t) (M t) (selfPairDOne b v t)
      (selfPairD b v t) (selfPairP b v t) (x t) (y t) (X t) (Y t)
    let R := fun t => selfPairRight 0 t 0 (J t) (M t) (selfPairDOne b v t)
      (selfPairD b v t) (selfPairP b v t) (x t) (y t) (Y t)
    Integrable F ν ∧ Integrable R ν ∧ (∫ t, R t ∂ν) = ∫ t, F t ∂ν := by
  intro ν r J M F R
  have hJ : ContinuousOn J (Icc (-1) 1) := by
    unfold J selfWJCoeffB selfWJCoeffV selfWJD r
    fun_prop
  have hM : ContinuousOn M (Icc (-1) 1) := by
    unfold M r
    fun_prop
  obtain ⟨iF, -, iR, -, -, he, -⟩ := self_pair_ht_two a ha 0 0 b v hJ hM hx hy hX hY hdx hdy
  exact ⟨iF, iR, he⟩

end HarmonicMap
