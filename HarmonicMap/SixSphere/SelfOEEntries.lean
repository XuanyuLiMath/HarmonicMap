module

public import HarmonicMap.Defs.SelfOE
public import HarmonicMap.SixSphere.SelfOBMixed
public import HarmonicMap.SixSphere.SelfOBPure
public import HarmonicMap.SixSphere.SelfNEFrame
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The four coefficients on each strong axis

III.7D.3 of `main.tex`. Use the diagonal coordinates
of the fixed matrix in both ordered products. Keep the sum
of the two mixed coefficients for the joint completion.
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
local notation "𝓒" => (ℝ × ℝ × ℝ × ℝ)
local notation "𝓟" => (Fin 6 → Fin 6 → 𝕄)

/-- The ordered vectors in (FI9) with all five interval estimates. -/
theorem self_oe_entries (S : 𝕄) (hz : S.trace = 0) (hd : ∀ i j, i ≠ j → S i j = 0)
    (b v : 𝔽) {k : ℝ} (hk : 0.33 ≤ k) (hk' : k ≤ 0.71)
    {a c w z : 𝓡} {f h m n : 𝓒} {r s : ℝ}
    (h₃ : selfNWThree a f w r m) (h₅ : selfNWFive c h z s n) :
    let p := 52 * ‖S‖ / 6.85
    let x := selfOEB S b v k a c f h
    let y := selfOEV S b v k a c f h
    p ≤ 1 → ∃ α β κ γ : Fin 6 → ℝ, ∀ i,
      x i = α i * b i + β i * v i ∧ y i = κ i * b i + γ i * v i ∧
      -15.66 ≤ -selfOBA p k ∧ α i ∈ Icc (-selfOBA p k) (selfOBB p k) ∧
      β i ∈ Icc 21.69 79.2 ∧ |κ i| ≤ 7.44 * p ∧
      β i + κ i ∈ Icc 14 87 ∧ γ i ∈ Icc (-0.45) 35.6 := by
  intro p x y hp'
  have hp : 0 ≤ p := by unfold p; positivity
  obtain ⟨hm, he⟩ := self_ne_frame S hz hd
  let α := fun i => a.1 + k * c.1 + (f.1 + k * h.1) * S i i
  let β := fun i => a.2.1 + k * c.2.1 + (f.2.1 + k * h.2.1) * S i i
  let κ := fun i => (f.2.2.1 + k * h.2.2.1) * S i i
  let γ := fun i => a.2.2 + k * c.2.2 + (f.2.2.2 + k * h.2.2.2) * S i i
  refine ⟨α, β, κ, γ, fun i => ?_⟩
  obtain ⟨ha, hα, hγ⟩ := self_ob_pure hp hp' hk hk' (he i) h₃.1 h₅.1 h₃.2.1 h₅.2.1
  obtain ⟨hβ, hκ, hβκ⟩ := self_ob_mixed hp hp' hk hk' (he i) h₃.1 h₅.1 h₃.2.1 h₅.2.1
  refine ⟨?_, ?_, ha, hα, hβ, hκ, hβκ, hγ⟩
  · change (a.1 + k * c.1) * b i + (a.2.1 + k * c.2.1) * v i +
      (f.1 + k * h.1) * toEuclideanLin S b i +
      (f.2.1 + k * h.2.1) * toEuclideanLin S v i = _
    rw [hm, hm]
    unfold α β
    ring
  · change (a.2.2 + k * c.2.2) * v i +
      (f.2.2.1 + k * h.2.2.1) * toEuclideanLin S b i +
      (f.2.2.2 + k * h.2.2.2) * toEuclideanLin S v i = _
    rw [hm, hm]
    unfold κ γ
    ring

end HarmonicMap
