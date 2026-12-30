module

public import HarmonicMap.SixSphere.SelfNOClose
public import HarmonicMap.SixSphere.SelfNPPoint
public import HarmonicMap.SixSphere.SelfNPProj
public import HarmonicMap.SixSphere.SelfNMLow
public import HarmonicMap.SixSphere.SelfNMHYB
public import HarmonicMap.SixSphere.SelfNMHYV
public import HarmonicMap.SixSphere.SelfNGSigned
public import HarmonicMap.SixSphere.SelfLIOperator
import Mathlib.Tactic.Ring

/-!
# The projected trace source

III.7B.6 of `main.tex`. The shift uses the actual g. Apply the
operator bound only to the signed matrix terms in the trace.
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

local notation "𝓡" => (ℝ × ℝ × ℝ)

/-- (FI14) and (7B.7) for the trace of the original source (FL2). -/
theorem self_np_trace (a : 𝔼) (ha : ‖a‖ = 1) (b v m : 𝔽) (hm : v = m + (0.2 : ℝ) • b)
    (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0)
    {h : ℝ} (hh : 0 ≤ h) (hh' : h ≤ 0.0203) (u : ℝ)
    {g c : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 5 / 3) (hc : 0 ≤ c) (hc' : c ≤ 3) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let p := 52 * ‖S‖ / 6.85
    let δ := 0.05 + 0.19 * p ^ 2
    let F := selfMRTrace (selfMSForm ν p g δ c h u b v m S)
    p ≤ 1 → selfNOTrace ν (fun t => F t - 2 * u * h) p ‖b‖ ‖v‖ ⟪b, v⟫ := by
  intro ν p δ F hp
  have hp₀ : 0 ≤ p := by dsimp only [p]; positivity
  obtain ⟨u₁, u₂, v₁, v₂, j₁, j₂, k₁, k₂, hr, hA, hD⟩ :=
    self_ng_signed a ha b v hh hh' S hp₀ hp hg hg' hc hc'
  obtain ⟨x, hx, hX⟩ := self_nm_hbb a ha
  obtain ⟨y, hy, hY⟩ := self_nm_hbv a ha
  obtain ⟨z, hz, hZ⟩ := self_nm_hvv a ha
  obtain ⟨r₃, r₅, r₇, hr₃, hr₅, hr₇, hR⟩ := self_nm_hyb a ha
  obtain ⟨s₃, s₅, s₇, hs₃, hs₅, hs₇, hS⟩ := self_nm_hyv a ha
  let B := ⟪b, toEuclideanLin S b⟫
  let Z := ⟪b, toEuclideanLin S v⟫
  let W := ⟪v, toEuclideanLin S v⟫
  have aux (x y : 𝔽) : |⟪x, toEuclideanLin S y⟫| ≤ 0.1203 * p * ‖x‖ * ‖y‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [mul_right_comm (0.1203 * p), mul_comm _ ‖x‖]
    exact mul_le_mul_of_nonneg_left (self_li_operator S hs ht y) (norm_nonneg _)
  have hB : |B| ≤ 0.1203 * p * ‖b‖ ^ 2 := by rw [sq, ← mul_assoc]; exact aux b b
  have hW : |W| ≤ 0.1203 * p * ‖v‖ ^ 2 := by rw [sq, ← mul_assoc]; exact aux v v
  refine self_no_close hr hp₀ hp (norm_nonneg _) (norm_nonneg _) (abs_real_inner_le_norm b v)
    hB (aux b v) hW hx hy hz hr₃ hs₃ hr₅ hs₅ hr₇ hs₇ ?_
  have hq := self_np_proj a ha ‖b‖ ‖v‖ ⟪b, v⟫ B Z W u₁ u₂ v₁ v₂ hX hY hZ hR hS
  refine self_nl_congr a ha ?_ hq
  intro t ht'
  exact self_np_point ν p g δ c h u b v m hm S hs ht u₁ u₂ v₁ v₂ j₁ j₂ k₁ k₂ t ht' hA hD

end HarmonicMap
