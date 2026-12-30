module

public import HarmonicMap.SixSphere.SelfLUBound
public import HarmonicMap.SixSphere.SelfLVColumns
public import HarmonicMap.SixSphere.SelfLVShape
public import HarmonicMap.SixSphere.SelfLVContinuous

/-!
# The four charges for the actual varying source

III.6B.3 of `main.tex`. Evaluate both columns on the
same linear field. The estimates on the radial pairs
in (6B.5) are still to be applied.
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

local notation "𝓧" => (ℝ × 𝕄 × 𝕄 × 𝕄 × 𝕄 × 𝕄)

/-- The estimate (6B.4) for the six rows of (6A.3), including the constant corrections. -/
theorem self_lv_bound (a : 𝔼) (ha : ‖a‖ = 1)
    (b v : 𝔽) {h h' : ℝ → ℝ} {S N S' N' : ℝ → 𝕄}
    (hh : ContinuousOn h (Icc (-1) 1)) (hs : ContinuousOn S (Icc (-1) 1))
    (hn : ContinuousOn N (Icc (-1) 1)) (hh' : ContinuousOn h' (Icc (-1) 1))
    (hs' : ContinuousOn S' (Icc (-1) 1)) (hn' : ContinuousOn N' (Icc (-1) 1))
    (he : ∀ t, (S t)ᵀ = S t ∧ (S t).trace = 0 ∧ (N t)ᵀ = -N t)
    (he' : ∀ t, (S' t)ᵀ = S' t ∧ (S' t).trace = 0 ∧ (N' t)ᵀ = -N' t)
    {w : ℝ} (hw : 1 < w)
    {p g m : ℝ} (hp : 0 ≤ p) (hp' : p < 1) (hg : 0 ≤ g)
    (hg' : g < 5 / 3) (hm : m < 0.243) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let f := fun t => selfLSSource b v (h t) (S t) (N t) (h' t) (S' t) (N' t) t
    let X := fun t => selfLVColumn 1 0 t (h t) (S t) (N t) (h' t) (S' t) (N' t)
    let Y := fun t => selfLVColumn 0 1 t (h t) (S t) (N t) (h' t) (S' t) (N' t)
    let δ := 0.05 + 0.19 * p ^ 2
    let c := max (40 * m - 6.72) 0
    let y := (selfLQY p g δ c)⁻¹
    let z := (selfLQZ p g δ c)⁻¹
    selfLTVariable ν p g δ c f ≤
      (20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2) *
        ((∫ t, selfLUPair w y z z (X t) (Y t) ∂ν) +
          selfLUPair w (selfLQMuY p g δ c) (selfLQMuZ p g δ c) (selfLQMuN p g δ c)
            (∫ t, X t ∂ν) (∫ t, Y t ∂ν)) := by
  intro ν f X Y δ c y z
  have hx := self_lv_continuous 1 0 hh hs hn hh' hs' hn'
  have hy := self_lv_continuous 0 1 hh hs hn hh' hs' hn'
  have hX (t : ℝ) : selfLUShape (X t) :=
    self_lv_shape 1 0 t _ _ _ _ _ _ (he t) (he' t)
  have hY (t : ℝ) : selfLUShape (Y t) :=
    self_lv_shape 0 1 t _ _ _ _ _ _ (he t) (he' t)
  unfold f
  simp_rw [self_lv_columns]
  exact self_lu_bound a ha b v hx hy hX hY hw hp hp' hg hg' hm

end HarmonicMap
