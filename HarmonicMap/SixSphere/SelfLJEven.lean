module

public import HarmonicMap.SixSphere.SelfLJPayment
public import HarmonicMap.SixSphere.SelfLGHigh
public import HarmonicMap.SixSphere.SelfLHLink
public import HarmonicMap.SixSphere.SelfLHMean
public import HarmonicMap.SixSphere.SelfLILink

/-!
# The even lower bound with no high mean

III.6B.1 of `main.tex`. The low polynomial and both
projection corrections are retained. All six remaining integrals
pass through unchanged.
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

private theorem lj_extend {X Y : ℝ} (h : X ≤ Y) (A B C D E F : ℝ) :
    X + A + B + C + D + E + F ≤ Y + A + B + C + D + E + F :=
  add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add h le_rfl)
    le_rfl) le_rfl) le_rfl) le_rfl) le_rfl

/-- Eliminate the high mean in the even part of the smooth-link comparison. -/
theorem self_lj_even {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (l R δ hB δ₀ c a d q τ w C C₀ : ℝ) (hτ : 0 < τ) (hw : 1 < w)
    (hc : 0 < C) (hc₀ : 0 < C₀) (hd : d ≤ a) :
    let M₀ := 75 * Real.pi / 256
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - m)
    let p := 52 * ‖S₀‖ / 6.85
    let h₀ := (M₀ - (∑ i : Fin 6, α i.castSucc) / 7) / M₀
    |h₀| ≤ 0.0203 →
    C + C₀ ≤ 36 * (a - d) + 2.2 - q - 15.25 * l * R - 1.406 * p ^ 2 / τ →
      selfLJEven u e f α l R δ hB δ₀ c τ w C C₀ ≤ selfLDEven u e f α l R δ hB δ₀ c a d q := by
  intro M₀ m S₀ p h₀ hh hb
  have h₁ := self_lg_high hu e f α hA w C hw hc
  have h₂ := self_lh_link hu e f α hτ
  have h₃ := self_li_link hu e f α hh
  have hg := self_lh_mean hu e f
  have hp := self_lj_payment hd hc₀ hb h₁ h₂ h₃ hg (integral_nonneg fun _ => sq_nonneg _)
  exact lj_extend hp _ _ _ _ _ _

end HarmonicMap
