module

public import HarmonicMap.SixSphere.SelfECPairIntegrable
public import HarmonicMap.SixSphere.SelfPairHTTwo
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The original adjacent pairing

III.5G.1 of `main.tex`. Transfer the derivative of the cubic to the
quadratic input before applying the operator estimate.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ

local notation "𝓑" => (Fin 6 → 𝓛)

/-- Use (HT2) with the strong vectors of (WJ) and (AF). -/
theorem self_ec_raw (a : 𝔼) (ha : ‖a‖ = 1) (i : ℕ) (δ : ℝ) (b v : 𝔽)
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
    let F := fun t => selfPairRaw i t (J t) (M t) (selfPairDOne b v t)
      (selfPairD b v t) (selfPairP b v t) (x t) (y t) (X t) (Y t)
    let L := fun t => selfPairLeft i t δ (J t) (M t) (selfPairDOne b v t)
      (selfPairD b v t) (selfPairP b v t) (x t) (y t) (X t)
    Integrable F ν ∧ Integrable L ν ∧ (∫ t, L t ∂ν) = ∫ t, F t ∂ν := by
  intro ν r J M F L
  have hJ : ContinuousOn J (Icc (-1) 1) := by
    unfold J selfWJCoeffB selfWJCoeffV selfWJD r
    fun_prop
  have hM : ContinuousOn M (Icc (-1) 1) := by unfold M r; fun_prop
  obtain ⟨iF, iL, -, -, he, -⟩ := self_pair_ht_two a ha i δ b v hJ hM hx hy hX hY hdx hdy
  exact ⟨iF, iL, he⟩

end HarmonicMap
