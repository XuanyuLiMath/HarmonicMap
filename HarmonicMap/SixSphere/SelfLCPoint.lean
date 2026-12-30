module

public import HarmonicMap.Defs.SelfLCTerms
public import HarmonicMap.SixSphere.SelfLCSquares
public import HarmonicMap.SixSphere.SelfLCCross
import Mathlib.Tactic.Ring

/-!
# Pointwise form of the fixed quadratic sources

III.6A.1 and III.6A.5 of `main.tex`. The two shifted squares and the last term of
(6A.1) supply the remaining contributions to (EV9). The high mean and
the divergence are kept with their signs.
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

/-- All three sources in (EV9) before the radial divergence integrates to zero. -/
theorem self_lc_point (b v : 𝔽) (h₀ : ℝ) (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0)
    (t : ℝ) (F Y D : 𝔽) (B : 𝔽 → 𝔽) (z : 𝓑) :
    let y := fun k => harmonicProj 5 2 (fun η : 𝕋 => B η k)
    let P := selfLCMean b v t
    let r := Real.sqrt (1 - t ^ 2)
    let U := Y + (1 / Real.sqrt 5) • P
    let T := D + (45 * Real.sqrt 5 / 66 * (t * (1 - 0.8 * t ^ 2))) • b
    let W := 2 * r * (∫ η : 𝕋, selfAKTheta ((54 : ℝ) • S) η * ⟪F, degreePart 5 2 B η⟫ ∂σ)
    selfLBLower y = Real.sqrt 6 • selfLALinear Y →
    selfLBLower z = Real.sqrt 6 • selfLALinear D →
      14 * ‖U‖ ^ 2 + 5.5 * ‖T‖ ^ 2 + selfLBFixed b v h₀ S t y + W =
        selfLCPure y z + selfLCCost b v t + selfLCLow b v h₀ S t y +
        selfLCHigh S (F - P) t y + 15 * Real.sqrt 5 / 2 * selfLCDiv b t y z := by
  intro y P r U T W hy hz
  have h₂ (k : Fin 6) : y k ∈ sphericalHarmonic 5 2 := harmonicProj_mem _ _ _
  unfold U T W selfLCHigh selfLCPure selfLCCost selfLCDiv
  rw [self_lc_squares Y D b P t hy hz, self_lc_cross_sub S r F P B,
    ← self_lc_fixed b v h₀ S hs ht t h₂]
  unfold r P y
  ring

end HarmonicMap
