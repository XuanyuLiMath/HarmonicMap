module

public import HarmonicMap.SixSphere.SelfECPoint
public import HarmonicMap.SixSphere.SelfECParameter
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Two losses on the linear and quadratic profiles

III.5G.2 of `main.tex`. The operator estimate sees half of the
lowering component of degree two. Keep its normalization explicit.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

local notation "𝓛" => Lp ℝ 2 σ

/-- Bound (EC1) with both costs of (EC3) using the squares of (5A.2). -/
theorem self_ec_loss (b v : 𝔽) {r z : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hz : z ^ 2 = 1 - r ^ 2)
    {B T : Fin 6 → 𝓛} (hb : ∀ k, B k ∈ sphericalHarmonic 5 2)
    (ht : ∀ k, T k ∈ sphericalHarmonic 5 2)
    (F : 𝔽 → 𝔽) (hF : Continuous fun w : 𝕋 => F w)
    (S₀ S N X Y : 𝕄) (h p : ℝ) (hs₀ : S₀ᵀ = S₀) (ht₀ : S₀.trace = 0)
    (hs : Sᵀ = S) (htr : S.trace = 0) (hn : Nᵀ = -N)
    (hx : Xᵀ = X) (hx₀ : X.trace = 0)
    (ho : ∀ U : 𝕄, Uᵀ = U → U.trace = 0 →
      (∫ w : 𝕋, ⟪degreePart 5 3 F w - selfAKLower X w, selfAKLower U w⟫ ∂σ) = 0) :
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let J := selfWJCoeffB r • b + selfWJCoeffV r • v
    let M := (51.8925 * r - 4.7175 * r ^ 3) • b +
      ((-298.03125) * r + 27.09375 * r ^ 3) • v
    let L := (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (B k))
    let A := 0.30 * (∑ k, ‖T k‖ ^ 2) +
      3.1 * ((∑ k, ‖B k‖ ^ 2) - 0.5 * ‖L‖ ^ 2)
    let I := fun D => selfPairLeft 2 z 0 J M (selfPairDOne b v z) (selfPairD b v z)
      (selfPairP b v z) B D T
    let D₀ := fun k => harmonicProj 5 3 (fun w : 𝕋 => F w k)
    let K := (54 : ℝ) • S₀
    let W := K - (selfAKRatio z / 2) • S
    let P := S + N - (h / Real.sqrt 6) • (1 : 𝕄)
    let R := selfAKProduct K P
    let a := Real.sqrt 3 * (1 / 2)
    let Q := selfAKLowerSquare X Y W a + selfAKComplementSquare (degreePart 5 3 F) R X Y
    let Γ := (54 * Real.sqrt 3 / 2 - (Real.sqrt 3 / 4) * selfAKRatio z) / 150
    let γ := -Real.sqrt 3 / 600 * selfAKRatio z
    let U := Γ • S₀ + γ • (S - S₀)
    let C := fun k => harmonicProj 5 3 (fun w : 𝕋 => selfAKLower U w k)
    ‖K‖ ≤ 7.114 * p →
    (∫ w, ⟪R w - selfAKLower Y w, selfAKLower Y w⟫ ∂σ) = 0 →
    -I C - (0.494 * p ^ 2 * Real.sqrt g * ‖P‖ ^ 2 + (1.60 * g / r ^ 2 + 0.80) * A) ≤
      r * (Q + ‖Y‖ ^ 2 / 300) + I D₀ := by
  intro g J M L A I D₀ K W P R a Q Γ γ U C hk ho'
  have h₀ : 0 ≤ (∑ k, ‖B k‖ ^ 2) - 0.5 * ‖L‖ ^ 2 := (self_ec_lower_mass hb).2
  have ha : 0 ≤ A := by unfold A; positivity
  have hg : 0 ≤ g := by unfold g; positivity
  refine self_ec_parameter p hg hr (sq_nonneg _) ha ?_
  intro η hη
  refine le_trans (self_ec_point b v hr hr' hz hb ht F hF S₀ S N X Y h p hs₀ ht₀
    hs htr hn hx hx₀ ho hη hk ho') (add_le_add_left ?_ _)
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hr.le

end HarmonicMap
