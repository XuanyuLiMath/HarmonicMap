module

public import HarmonicMap.SixSphere.SelfLEAct
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.Module
import Mathlib.Tactic.FunProp

/-!
# Orthogonality of the high mean to the projected columns

III.6B.1 of `main.tex`. Removing the low projection of a column
leaves the pairing with the high mean unchanged.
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

private theorem le_act_sub (b : 𝔽) (h k : ℝ) (S N T R : 𝕄) :
    selfLEAct (h - k) (S - T) (N - R) b =
      selfLEAct h S N b - selfLEAct k T R b := by
  simp only [selfLEAct, map_sub, LinearMap.sub_apply]
  module

/-- The high mean pairs only with the residual part of each column. -/
theorem self_le_high (a : 𝔼) (ha : ‖a‖ = 1) (b : 𝔽)
    {h : ℝ → ℝ} {S N : ℝ → 𝕄} {Y : ℝ → 𝔽}
    (hh : ContinuousOn h (Icc (-1) 1))
    (hs : ContinuousOn S (Icc (-1) 1)) (hn : ContinuousOn N (Icc (-1) 1))
    (hy : ContinuousOn Y (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let H := selfLEProj ν h
    let A := selfLEMat ν S
    let B := selfLEMat ν N
    let F := fun t => ⟪selfLEAct (h t) (S t) (N t) b, Y t⟫
    let G := fun t => ⟪selfLEAct (h t - H t) (S t - A t) (N t - B t) b, Y t⟫
    (∀ p : 𝔽, (∫ t, ⟪p, Y t⟫ ∂ν) = 0 ∧ (∫ t, (t ^ 2 - 1 / 7) * ⟪p, Y t⟫ ∂ν) = 0) →
    Integrable F ν ∧ Integrable G ν ∧ (∫ t, G t ∂ν) = ∫ t, F t ∂ν := by
  intro ν H A B F G ho
  obtain ⟨p, q, he⟩ := self_le_act_proj ν b h S N
  let U := fun t => ⟪p, Y t⟫
  let V := fun t => (t ^ 2 - 1 / 7) * ⟪q, Y t⟫
  have iF : Integrable F ν :=
    self_pair_integrable a ha ((self_le_act_continuous b hh hs hn).inner hy)
  have iU : Integrable U ν := self_pair_integrable a ha (continuousOn_const.inner hy)
  have iV : Integrable V ν := by
    have hq : ContinuousOn (fun t : ℝ => t ^ 2 - 1 / 7) (Icc (-1) 1) := by fun_prop
    exact self_pair_integrable a ha (hq.mul (continuousOn_const.inner hy))
  have hG : G = fun t => F t - (U t + V t) := by
    ext t
    unfold G F U V H A B
    rw [le_act_sub, he, inner_sub_left, inner_add_left, real_inner_smul_left]
  rw [hG]
  refine ⟨iF, iF.sub (iU.add iV), ?_⟩
  rw [integral_sub iF (iU.fun_add iV), integral_add iU iV, (ho p).1, (ho q).2, add_zero,
    sub_zero]

end HarmonicMap
