module

public import HarmonicMap.SixSphere.SelfECTwo
public import HarmonicMap.SixSphere.SelfECLift
public import HarmonicMap.SixSphere.SelfECShift
public import HarmonicMap.SixSphere.SelfECSpend
public import HarmonicMap.SixSphere.SelfModeAdd
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The residual lowering term after removing the cubic

III.5G.1 of `main.tex`. Apply the dual estimate to the translation by
the lowering cubic. The translation contributes the negative signed
term of (EC1). Only the multiplier part needs a free parameter.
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

/-- The pointwise comparison of (EC1) and (EC2) before estimating the multiplier. -/
theorem self_ec_expand (b v : 𝔽) {r z : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hz : z ^ 2 = 1 - r ^ 2)
    {B T : Fin 6 → 𝓛} (hb : ∀ k, B k ∈ sphericalHarmonic 5 2)
    (ht : ∀ k, T k ∈ sphericalHarmonic 5 2)
    (F : 𝔽 → 𝔽) (hF : Continuous fun w : 𝕋 => F w)
    (X W : 𝕄) (hx : Xᵀ = X) (hx₀ : X.trace = 0) (hw : Wᵀ = W) (hw₀ : W.trace = 0)
    (ho : ∀ U : 𝕄, Uᵀ = U → U.trace = 0 →
      (∫ w : 𝕋, ⟪degreePart 5 3 F w - selfAKLower X w, selfAKLower U w⟫ ∂σ) = 0)
    (P : 𝕋 → 𝔽) (hP : MemLp P 2 σ) (Y : 𝕄)
    (hy : (∫ w, ⟪P w - selfAKLower Y w, selfAKLower Y w⟫ ∂σ) = 0)
    (a : ℝ) {η : ℝ} (hη : 0 < η) :
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let J := selfWJCoeffB r • b + selfWJCoeffV r • v
    let M := (51.8925 * r - 4.7175 * r ^ 3) • b +
      ((-298.03125) * r + 27.09375 * r ^ 3) • v
    let L := (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (B k))
    let A := g / r ^ 2 * (0.30 * (∑ k, ‖T k‖ ^ 2) +
      3.1 * ((∑ k, ‖B k‖ ^ 2) - 0.5 * ‖L‖ ^ 2))
    let I := fun D => selfPairLeft 2 z 0 J M (selfPairDOne b v z) (selfPairD b v z)
      (selfPairP b v z) B D T
    let D₀ := fun k => harmonicProj 5 3 (fun w : 𝕋 => F w k)
    let C := fun k => harmonicProj 5 3 (fun w : 𝕋 => selfAKLower W w k)
    let Q := selfAKLowerSquare X Y W a + selfAKComplementSquare (degreePart 5 3 F) P X Y
    (-I ((a / 150) • C)) - (r * ((∫ w, ‖P w‖ ^ 2 ∂σ) / 100) / η + (1 + η) * A) ≤
      r * Q + I D₀ := by
  intro g J M L A I D₀ C Q
  let G := fun w : 𝔽 => F w + (a / 150) • selfAKLower W w
  let D := fun k => harmonicProj 5 3 (fun w : 𝕋 => G w k)
  let N := (selfModeV 3)⁻¹ • (∑ k, degreeStep 5 2 k (D k))
  let U := (∑ k, ‖D k‖ ^ 2) + 0.5 * ‖N‖ ^ 2
  have hD (k : Fin 6) : D k ∈ sphericalHarmonic 5 3 := harmonicProj_mem 5 3 _
  have h₀ : 0 ≤ (∑ k, ‖B k‖ ^ 2) - 0.5 * ‖L‖ ^ 2 := (self_ec_lower_mass hb).2
  have hA : 0 ≤ A := by unfold A g; positivity
  have hQ : 0 ≤ Q := by
    unfold Q selfAKLowerSquare selfAKComplementSquare
    exact add_nonneg (integral_nonneg fun _ => by positivity)
      (integral_nonneg fun _ => by positivity)
  obtain ⟨h₁, h₂⟩ := self_ec_lift F hF X W hx hx₀ hw hw₀ ho (a / 150)
  refine self_ec_spend (U := U) hr hη hA hQ (integral_nonneg fun _ => sq_nonneg _) ?_ ?_
  · exact h₂.trans_le (self_ec_shift (degreePart 5 3 F) P (self_ak_degree_mem F 3) hP
      X Y W a hη hy)
  · have he : I D = I D₀ + I ((a / 150) • C) := by
      change D = D₀ + (a / 150) • C at h₁
      rw [h₁]
      simp only [I, selfPairLeft]
      rw [self_mode_add_right, self_mode_add_right]
      ring
    rw [← he]
    exact self_ec_two b v hr hr' hz hb hD ht

end HarmonicMap
