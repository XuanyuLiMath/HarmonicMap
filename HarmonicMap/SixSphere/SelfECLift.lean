module

public import HarmonicMap.SixSphere.SelfECRecover
public import HarmonicMap.SixSphere.SelfECTranslate
public import HarmonicMap.SixSphere.SelfAKLowerPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The mass of the translated cubic

III.5G.1 of `main.tex`. Translation in a lowering direction leaves
the orthogonal complement unchanged. Recover the two masses using
the same projection witness as in (5A.2).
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

/-- The shifted test and its exact weighted norm. -/
theorem self_ec_lift (F : 𝔽 → 𝔽) (hF : Continuous fun w : 𝕋 => F w)
    (X W : 𝕄) (hx : Xᵀ = X) (hx₀ : X.trace = 0) (hw : Wᵀ = W) (hw₀ : W.trace = 0)
    (ho : ∀ U : 𝕄, Uᵀ = U → U.trace = 0 →
      (∫ w : 𝕋, ⟪degreePart 5 3 F w - selfAKLower X w, selfAKLower U w⟫ ∂σ) = 0) (c : ℝ) :
    let Q := fun w : 𝔽 => F w + c • selfAKLower W w
    let B := fun k => harmonicProj 5 3 (fun w : 𝕋 => F w k)
    let C := fun k => harmonicProj 5 3 (fun w : 𝕋 => selfAKLower W w k)
    let D := fun k => harmonicProj 5 3 (fun w : 𝕋 => Q w k)
    let N := (selfModeV 3)⁻¹ • (∑ k, degreeStep 5 2 k (D k))
    let Z := fun w : 𝕋 => selfAKLower X w + c • selfAKLower W w
    D = B + c • C ∧
      100 * ((∑ k, ‖D k‖ ^ 2) + 0.5 * ‖N‖ ^ 2) =
        150 * (∫ w : 𝕋, ‖Z w‖ ^ 2 ∂σ) +
        100 * (∫ w : 𝕋, ‖degreePart 5 3 F w - selfAKLower X w‖ ^ 2 ∂σ) := by
  intro Q B C D N Z
  obtain ⟨hc, he, hd⟩ := self_ec_translate F hF W hw hw₀ c
  refine ⟨funext he, ?_⟩
  let A := X + c • W
  have ha : Aᵀ = A := by simp [A, hx, hw]
  have ht : A.trace = 0 := by simp [A, hx₀, hw₀]
  have hz (w : 𝕋) : selfAKLower A w = Z w := by
    simp only [A, Z, self_ak_lower_add, self_ec_lower_smul]
  have hq : (fun w : 𝕋 => degreePart 5 3 Q w - selfAKLower A w) =ᵐ[σ]
      fun w => degreePart 5 3 F w - selfAKLower X w := by
    filter_upwards [hd] with w h
    rw [hz, h]
    exact add_sub_add_right_eq_sub _ _ _
  have hp (U : 𝕄) (hu : Uᵀ = U) (ht₀ : U.trace = 0) :
      (∫ w : 𝕋, ⟪degreePart 5 3 Q w - selfAKLower A w, selfAKLower U w⟫ ∂σ) = 0 := by
    refine Eq.trans ?_ (ho U hu ht₀)
    exact integral_congr_ae (hq.mono fun w h => congrArg (fun v => ⟪v, selfAKLower U w⟫) h)
  refine (self_ec_recover Q hc A ha ht hp).trans ?_
  simp_rw [hz]
  apply congrArg (150 * (∫ w : 𝕋, ‖Z w‖ ^ 2 ∂σ) + ·)
  apply congrArg ((100 : ℝ) * ·)
  apply integral_congr_ae
  filter_upwards [hq] with w h
  rw [← hz, h]

end HarmonicMap
