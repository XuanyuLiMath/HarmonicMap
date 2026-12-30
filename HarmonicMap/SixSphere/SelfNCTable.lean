module

public import HarmonicMap.SixSphere.SelfNCRaise
public import HarmonicMap.SixSphere.SelfNCTangent
public import HarmonicMap.SixSphere.SelfNCLower
public import HarmonicMap.SixSphere.SelfNCImprove
public import HarmonicMap.SixSphere.SelfNBReduce
import Mathlib.Tactic.Linarith

/-!
# The twelve charges with both signed gains

III.7B.3 of `main.tex`. The diagonal hypothesis is a pointwise
bound on the singular frame. The same frame gives all eight signed inputs.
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

/-- The table (7B.3) including the refinement (FR26) on the fixed inverse. -/
theorem self_nc_table (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽)
    {h : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 0.0203)
    (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0)
    (e : Fin 6 → ℝ) (hL : ∀ z i, toEuclideanLin S z i = e i * z i)
    {g m : ℝ} (hg : 0 ≤ g) (hg' : g < 5 / 3) (hm : m < 0.243) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let p := 52 * ‖S‖ / 6.85
    let q := min g 0.70
    let δ := 0.05 + 0.19 * p ^ 2
    let c := max (40 * m - 6.72) 0
    let X := ‖b‖
    let V := ‖v‖
    let Y := ⟪b, v⟫
    p < 1 → (∀ i, |e i| ≤ 0.1203 * p) → selfMZData ν b v h →
    selfLTFixed ν p g δ c (selfLSFixed b v h S) / 4 ≤
      selfNCY p q X V + 0.00326 * p ^ 2 * selfNCA q X V + 0.000724 * p ^ 2 * selfNCN q X V -
        ((0.267 + 1.86 * p + 4.53 * p ^ 2) * (X * V + Y) - 2.81 * p * V ^ 2) := by
  intro ν p q δ c X V Y hp he hx
  have hp₀ : 0 ≤ p := by dsimp only [p]; positivity
  have hq : 0 ≤ q := le_min hg (by norm_num)
  have hq' : q ≤ 0.70 := min_le_right _ _
  have hc : c ≤ 3 := max_le (by linarith only [hm] : 40 * m - 6.72 ≤ 3) (by norm_num)
  have hy : 0 ≤ X * V + Y := by
    dsimp only [X, V, Y]
    linarith only [(abs_le.mp (abs_real_inner_le_norm b v)).1]
  obtain ⟨a₀, a₁, a₂, a₃, a₄, b₀, b₁, b₂, b₃, b₄, c₀, c₁, c₂, c₃, c₄⟩ :=
    self_na_clip hp₀ hp.le hq hq' hc
  have hr := self_nb_reduce a ha b v h S hs ht hg hg' hm hp hx
  refine (div_le_div_of_nonneg_right hr (by norm_num : (0 : ℝ) ≤ 4)).trans ?_
  unfold selfNBVector
  exact self_nc_join hp₀ hq hq' hy
    (self_nc_lower a ha b v h (toEuclideanLin S).toContinuousLinearMap e hL
      hp₀ hq hh hh' he a₀ a₁ a₂ a₃ a₄ hx)
    (self_nc_raise ν b v hq b₀ b₁ b₂ b₃ b₄ hx.2.2.1)
    (self_nc_tangent ν b v hq c₀ c₁ c₂ c₃ c₄ hx.2.2.2)

end HarmonicMap
