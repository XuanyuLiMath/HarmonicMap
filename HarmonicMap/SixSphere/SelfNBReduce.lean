module

public import HarmonicMap.SixSphere.SelfNBColumns
public import HarmonicMap.Defs.SelfNB
public import HarmonicMap.SixSphere.SelfMXFixed
public import HarmonicMap.SixSphere.SelfNAClip
import Mathlib.Tactic.Linarith

/-!
# The fixed inverse in vector coordinates

III.7B.3 of `main.tex`. The argument clips only the cost of
the fixed source. It keeps the vector sign before every angular contraction.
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
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Reduce (EV10) to three vector costs with the smaller parameter q. -/
theorem self_nb_reduce (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽) (h : ℝ)
    (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0)
    {g m : ℝ} (hg : 0 ≤ g) (hg' : g < 5 / 3) (hm : m < 0.243)
    (hp : 52 * ‖S‖ / 6.85 < 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let p := 52 * ‖S‖ / 6.85
    let q := min g 0.70
    let δ := 0.05 + 0.19 * p ^ 2
    let c := max (40 * m - 6.72) 0
    selfMZData ν b v h →
    selfLTFixed ν p g δ c (selfLSFixed b v h S) ≤ selfNBVector ν p q δ c b v h S := by
  intro ν p q δ c hx
  have hp₀ : 0 ≤ p := by dsimp only [p]; positivity
  have hq : 0 ≤ q := le_min hg (by norm_num)
  have hc : c ≤ 3 := max_le (by linarith only [hm] : 40 * m - 6.72 ≤ 3) (by norm_num)
  have hy : ContinuousOn (selfNBLine b v h S) (Icc (-1) 1) :=
    hx.1.1.add ((toEuclideanLin S).continuous_of_finiteDimensional.comp_continuousOn hx.2.1.1)
  obtain ⟨a₀, a₁, a₂, -, -, b₀, b₁, b₂, -, -, c₀, c₁, c₂, -, -⟩ :=
    self_na_clip hp₀ hp.le hq (min_le_right _ _) hc
  refine (self_mx_fixed ν hp₀ hp hg hg' hm (selfLSFixed b v h S)).trans ?_
  unfold selfLTFixed selfNBVector
  exact add_le_add (add_le_add
    (self_nb_line a ha hy (le_trans (by positivity) a₁)
      (le_trans (by positivity) a₀) (le_trans (by positivity) a₂))
    (self_nb_raise a ha hx.2.2.1.1 (le_trans (by positivity) b₁)
      (le_trans (by positivity) b₀) (le_trans (by positivity) b₂) S hs ht))
    (self_nb_tangent a ha hx.2.2.2.1 (le_trans (by positivity) c₁)
      (le_trans (by positivity) c₀) (le_trans (by positivity) c₂) S hs ht)

end HarmonicMap
