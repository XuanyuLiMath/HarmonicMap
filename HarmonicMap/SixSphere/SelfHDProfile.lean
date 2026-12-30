module

public import HarmonicMap.SixSphere.SelfHDFull
public import HarmonicMap.SixSphere.SelfECProfile

import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The two reflected high profiles

III.5B.2 of `main.tex`. Subtract the low projections from each
parity before differentiating the high remainder.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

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

/-- The high field and its derivative are obtained from the same four subtractions. -/
theorem self_hd_profile {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (c : ℝ) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪u (Z t w), f k.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪conformalField u a (Z t w), f k.castSucc⟫ : ℝ))
    let F := fun t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
    let D := fun t w => (1 / 2 : ℝ) • (d t w - c • d (-t) w)
    let qₙ := fun i t k => harmonicProj 5 i (fun η : 𝕋 => F t η k)
    let Qₙ := fun i t k => harmonicProj 5 i (fun η : 𝕋 => D t η k)
    ∃ x X : ℝ → 𝓑, (∀ t ∈ Icc (-1 : ℝ) 1, ∀ k, ⇑(x t k) =ᵐ[σ] fun η : 𝕋 => F t η k) ∧
      (∀ t ∈ Icc (-1 : ℝ) 1, ∀ k, ⇑(X t k) =ᵐ[σ] fun η : 𝕋 => D t η k) ∧
      let y := x - qₙ 0 - qₙ 1 - qₙ 2 - qₙ 3
      let Y := X - Qₙ 0 - Qₙ 1 - Qₙ 2 - Qₙ 3
      ContinuousOn y (Icc (-1) 1) ∧ ContinuousOn Y (Icc (-1) 1) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt y ((1 - t ^ 2)⁻¹ • Y t) t := by
  intro B a r Z q d F D qₙ Qₙ
  obtain ⟨x, X, cx, cX, dx, hx, hX⟩ := self_hd_full hu e f c
  have hp (i : ℕ) : ContinuousOn (qₙ i) (Icc (-1) 1) ∧ ContinuousOn (Qₙ i) (Icc (-1) 1) ∧
      ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt (qₙ i) ((1 - t ^ 2)⁻¹ • Qₙ i t) t :=
    self_ec_profile hu e f c i
  refine ⟨x, X, hx, hX, ?_⟩
  intro y Y
  have cq (i) := (hp i).1
  have cZ (i) := (hp i).2.1
  refine ⟨(((cx.sub (cq 0)).sub (cq 1)).sub (cq 2)).sub (cq 3),
    (((cX.sub (cZ 0)).sub (cZ 1)).sub (cZ 2)).sub (cZ 3), fun t ht => ?_⟩
  have dq (i) := (hp i).2.2 t ht
  simp only [Y, Pi.sub_apply, smul_sub]
  exact ((((dx t ht).sub (dq 0)).sub (dq 1)).sub (dq 2)).sub (dq 3)

end HarmonicMap
