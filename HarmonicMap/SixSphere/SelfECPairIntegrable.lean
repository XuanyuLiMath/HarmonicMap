module

public import HarmonicMap.Defs.SelfRadialPair
public import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfPairDerivative
import HarmonicMap.SixSphere.SelfPairContinuous
import HarmonicMap.SixSphere.SelfPairShift
public import HarmonicMap.Defs.SelfWJ
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Integrability for the signed cubic pairing

III.5G.1 of `main.tex`. The translated output is a continuous angular
family. No radial derivative of that translation is required here.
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

/-- The left side of (HT2) is integrable without differentiating its output. -/
theorem self_ec_pair_integrable (a : 𝔼) (ha : ‖a‖ = 1) (i : ℕ) (δ : ℝ) (b v : 𝔽)
    {x y X : ℝ → 𝓑} (hx : ContinuousOn x (Icc (-1) 1))
    (hy : ContinuousOn y (Icc (-1) 1)) (hX : ContinuousOn X (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let J := fun t => selfWJCoeffB (r t) • b + selfWJCoeffV (r t) • v
    let M := fun t => (51.8925 * r t - 4.7175 * r t ^ 3) • b +
      ((-298.03125) * r t + 27.09375 * r t ^ 3) • v
    Integrable (fun t => selfPairLeft i t δ (J t) (M t) (selfPairDOne b v t)
      (selfPairD b v t) (selfPairP b v t) (x t) (y t) (X t)) ν := by
  intro ν r J M
  have hJ : ContinuousOn J (Icc (-1) 1) := by
    unfold J selfWJCoeffB selfWJCoeffV selfWJD r
    fun_prop
  have hM : ContinuousOn M (Icc (-1) 1) := by unfold M r; fun_prop
  have hD : ContinuousOn (selfPairD b v) (Icc (-1) 1) := by unfold selfPairD; fun_prop
  have hd : ContinuousOn (fun t => (3 : ℝ) • selfPairDOne b v t - selfPairP b v t)
      (Icc (-1) 1) := by unfold selfPairDOne selfPairP; fun_prop
  have cY : ContinuousOn (fun _ : ℝ => (0 : 𝓑)) (Icc (-1) 1) := continuousOn_const
  have hF := self_pair_raw_continuous i b v hJ hM hx hy hX cY
  have hV : ContinuousOn (fun t => selfPairDiv t (selfPairDOne b v t) (selfPairD b v t)
      (selfPairP b v t) (y t) (x t) 0 (X t)) (Icc (-1) 1) :=
    (continuousOn_id.mul ((self_pair_continuous hD cY hx).add
      (self_pair_continuous hD hy hX))).add (self_pair_continuous hd hy hx)
  refine (self_pair_integrable a ha (hF.add ((continuousOn_const (c := (2 : ℝ))).mul hV))).congr ?_
  filter_upwards [self_pair_ae a ha] with t ht
  exact (self_pair_left i ht δ (J t) (M t) (selfPairDOne b v t) (selfPairD b v t)
    (selfPairP b v t) (x t) (y t) (X t) 0).symm

end HarmonicMap
