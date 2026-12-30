module

public import HarmonicMap.Defs.SelfLA
public import HarmonicMap.SixSphere.SelfLBTransfer
public import HarmonicMap.SixSphere.SelfLBCubicMap
public import HarmonicMap.SixSphere.SelfECPairIntegrable
import HarmonicMap.SixSphere.SelfModeAdd
import Mathlib.Tactic.FunProp

/-!
# Splitting the cubic shift before derivative transfer

III.6A.5 of `main.tex`, (EC5) and (EV9). Transfer the derivative
for the fixed matrix and keep it on degree two for the variable part.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓑" => (Fin 6 → Lp ℝ 2 (sphereMeasure 𝔽))
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem lb_shift_add (t : ℝ) (J M d D P : 𝔽) (y Y u w : 𝓑) :
    selfPairLeft 2 t 0 J M d D P y (u + w) Y =
      selfPairLeft 2 t 0 J M d D P y u Y + selfPairLeft 2 t 0 J M d D P y w Y := by
  simp only [selfPairLeft, self_mode_add_right, mul_add]
  exact add_add_add_comm _ _ _ _

private theorem lb_shift_cubic (U V : 𝕄) (c d : ℝ) :
    selfLBCubic (c • U + d • V) = c • selfLBCubic U + d • selfLBCubic V := by
  obtain ⟨C, hC⟩ := self_lb_cubic_map
  rw [← hC, map_add, map_smul, map_smul]

/-- The integrated cubic shift separates into a fixed and a variable contribution. -/
theorem self_lb_shift (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽) (S₀ : 𝕄)
    {S : ℝ → 𝕄} {y Y : ℝ → 𝓑} (hS : ContinuousOn S (Icc (-1) 1))
    (hy : ContinuousOn y (Icc (-1) 1)) (hY : ContinuousOn Y (Icc (-1) 1))
    (hdy : ∀ t ∈ Ioo (-1) 1, HasDerivAt y ((1 - t ^ 2)⁻¹ • Y t) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let J := fun t => selfWJCoeffB (r t) • b + selfWJCoeffV (r t) • v
    let M := selfLAM b v
    let d := selfPairDOne b v
    let D := selfPairD b v
    let P := selfPairP b v
    let C := selfLBCubic S₀
    let I := fun t z => selfPairLeft 2 t 0 (J t) (M t) (d t) (D t) (P t) (y t) z (Y t)
    let F := fun t => I t (selfLBCubic
      (selfLBGamma t • S₀ + selfLBGammaVar t • (S t - S₀)))
    let L := fun t => selfPairRight 2 t 0 (J t) (M t) (d t) (D t) (P t)
      (y t) (selfLBGamma t • C) (selfLBGammaT t • C)
    let R := fun t => I t (selfLBGammaVar t • selfLBCubic (S t - S₀))
    Integrable F ν ∧ Integrable L ν ∧ Integrable R ν ∧
      (∫ t, F t ∂ν) = (∫ t, L t ∂ν) + ∫ t, R t ∂ν := by
  intro ν r J M d D P C I F L R
  have hJ : ContinuousOn J (Icc (-1) 1) := by
    unfold J selfWJCoeffB selfWJCoeffV selfWJD r
    fun_prop
  have hM : ContinuousOn M (Icc (-1) 1) := by
    unfold M selfLAM selfOCFiveMB selfOCFiveMV
    fun_prop
  let G := fun t => I t (selfLBGamma t • C)
  have ht : Integrable G ν ∧ Integrable L ν ∧ (∫ t, G t ∂ν) = ∫ t, L t ∂ν :=
    self_lb_transfer a ha b v hJ hM hy hY hdy C
  have hc : ContinuousOn (fun t => selfLBGammaVar t • selfLBCubic (S t - S₀))
      (Icc (-1) 1) := by
    obtain ⟨T, hT⟩ := self_lb_cubic_map
    rw [← hT]
    exact self_lb_gamma.2.1.continuousOn.smul
      (T.continuous.comp_continuousOn (hS.sub continuousOn_const))
  have iR : Integrable R ν := self_ec_pair_integrable a ha 2 0 b v hy hc hY
  have he : F = fun t => G t + R t := by
    funext t
    dsimp only [F, G, R, I, C]
    rw [lb_shift_cubic, lb_shift_add]
  rw [he, integral_add ht.1 iR, ht.2.2]
  exact ⟨ht.1.add iR, ht.2.1, iR, rfl⟩

end HarmonicMap
