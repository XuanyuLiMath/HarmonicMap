module

public import HarmonicMap.SixSphere.SelfLDDeriv
public import HarmonicMap.SixSphere.SelfLDForward
public import HarmonicMap.SixSphere.SelfLBSeparate
import Mathlib.Tactic.Module

/-!
# The signed pair and its adjoint

III.6A.5 of `main.tex`. The two placements use the same raw
linear coefficient and the same varying cubic. The derivative of
the scalar multiplier contributes only to A.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Both placements of the derivative in table (6A.3), before radial integration. -/
theorem self_ld_point (b v : 𝔽) (O R : 𝕄) {x X : 𝓑}
    (hx : ∀ k, ⇑(x k) =ᵐ[σ] fun η => toEuclideanLin O (η : 𝔽) k)
    (hX : ∀ k, ⇑(X k) =ᵐ[σ] fun η => toEuclideanLin R (η : 𝔽) k)
    {y Y : 𝓑} (hy : ∀ k, y k ∈ sphericalHarmonic 5 2)
    (hY : ∀ k, Y k ∈ sphericalHarmonic 5 2) {t : ℝ} (hz : t ∈ Icc (-1 : ℝ) 1) :
    let r := Real.sqrt (1 - t ^ 2)
    let J := selfWJCoeffB r • b + selfWJCoeffV r • v
    let M := selfLAM b v t
    let d := selfPairDOne b v t
    let D := selfPairD b v t
    let P := selfPairP b v t
    let S := selfAKSym O
    let N := selfAKSkew O
    let h := -selfAKTrace O
    let C := selfLBGammaVar t • selfLBCubic S
    let E := selfLBGammaT t • selfLBCubic S + selfLBGammaVar t • selfLBCubic (selfAKSym R)
    selfPairLeft 1 t 0 J M d D P x y X - selfPairRight 2 t 0 J M d D P y C E =
        selfLDSource b v h S N (-selfAKTrace R) (selfAKSym R) (selfAKSkew R) t y ∧
      selfPairRight 1 t 0 J M d D P x y Y - selfPairLeft 2 t 0 J M d D P y C Y =
        selfLBVarying b v h S N t y Y := by
  intro r J M d D P S N h C E
  let c := selfLBGammaVar t
  let L := c • ((6 : ℝ) • d + P) - (2 * t * selfLBGammaT t) • D
  have hA : (-3 * Real.sqrt 3) • L = selfLDA b v t := by
    unfold L c d P D selfLDA selfLCNuT
    rw [(self_lc_weight t).1]
    module
  have hU : J + M = selfLAU b v t := self_la_coefficients b v hz
  obtain ⟨hs, ht, hn, -⟩ := self_ak_frame O
  obtain ⟨hs', ht', hn', -⟩ := self_ak_frame R
  constructor
  · have hf := self_ld_forward O R hx hX J M d D P t c (selfLBGammaT t) hy
    dsimp only at hf
    rw [hU, self_ld_rows _ _ _ hs ht hn _ _ _ _ t,
      self_ld_deriv b v _ _ _ hs' ht' hn' t t, hA] at hf
    exact hf
  · have hf := self_lb_variable O hx J M d D P t c hy hY
    dsimp only at hf
    rw [hU] at hf
    exact hf

end HarmonicMap
