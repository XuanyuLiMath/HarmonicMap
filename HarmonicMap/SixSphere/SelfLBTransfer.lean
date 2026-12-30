module

public import HarmonicMap.SixSphere.SelfPairHTTwo
public import HarmonicMap.SixSphere.SelfLBGamma
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Transferring the derivative to the constant cubic shift

III.6A.5 of `main.tex`. Apply (6A.2) to the pair of angular degrees
two and three with the fixed cubic multiplied by Γ.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓑" => (Fin 6 → Lp ℝ 2 (sphereMeasure 𝔽))

/-- Both placements are integrable and have the same signed height integral. -/
theorem self_lb_transfer (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽)
    {J M : ℝ → 𝔽} {y Y : ℝ → 𝓑}
    (hJ : ContinuousOn J (Icc (-1) 1)) (hM : ContinuousOn M (Icc (-1) 1))
    (hy : ContinuousOn y (Icc (-1) 1)) (hY : ContinuousOn Y (Icc (-1) 1))
    (hdy : ∀ t ∈ Ioo (-1) 1, HasDerivAt y ((1 - t ^ 2)⁻¹ • Y t) t) (C : 𝓑) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let d := selfPairDOne b v
    let D := selfPairD b v
    let P := selfPairP b v
    let L := fun t => selfPairLeft 2 t 0 (J t) (M t) (d t) (D t) (P t)
      (y t) (selfLBGamma t • C) (Y t)
    let R := fun t => selfPairRight 2 t 0 (J t) (M t) (d t) (D t) (P t)
      (y t) (selfLBGamma t • C) (selfLBGammaT t • C)
    Integrable L ν ∧ Integrable R ν ∧ (∫ t, L t ∂ν) = ∫ t, R t ∂ν := by
  intro ν d D P L R
  obtain ⟨hc, -, hd, h⟩ := self_lb_gamma
  let g := fun t => selfLBGamma t • C
  let G := fun t => selfLBGammaT t • C
  have cg : ContinuousOn g (Icc (-1) 1) := hc.continuousOn.smul continuousOn_const
  have cG : ContinuousOn G (Icc (-1) 1) := hd.continuousOn.smul continuousOn_const
  have dg (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) :
      HasDerivAt g ((1 - t ^ 2)⁻¹ • G t) t := by
    rw [show G t = selfLBGammaT t • C from rfl, smul_smul]
    exact (h t ht).1.smul_const C
  obtain ⟨-, iL, iR, -, hL, hR, -⟩ :=
    self_pair_ht_two a ha 2 0 b v hJ hM hy cg hY cG hdy dg
  exact ⟨iL, iR, hL.trans hR.symm⟩

end HarmonicMap
