module

public import HarmonicMap.Defs.SelfAKOdd
public import HarmonicMap.SixSphere.SelfAKNet
public import HarmonicMap.SixSphere.SelfAKOddPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# Odd angular terms in the height variable

III.5A.2 of `main.tex`. Replace the radius by the square root of one minus the
squared height. The potential now matches the derivative identity exactly.
-/

open MeasureTheory Metric Set Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem ak_odd_regroup (a X Y b c d e : ℝ) :
    a * (X + Y) + b + c - d + e = a * X + a * Y + (b + c - d + e) := by ring

/-- Compare the raw and retained terms of (AK1) with the two derivative gains. -/
theorem self_ak_odd_height (u : Fin 6 → ℝ) (hu : (diagonal u).trace = 0)
    (S N : 𝕄) (hs : Sᵀ = S) (hs₀ : S.trace = 0) (hn : Nᵀ = -N)
    {p z : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : ‖diagonal u‖ ≤ 7.114 * p)
    (hz : z ∈ Icc (-1 : ℝ) 1) (h : ℝ) :
    selfAKOddBound p S N h z ≤ selfAKGain z * ‖S‖ ^ 2 + selfAKGain z * ‖N‖ ^ 2 +
      selfAKOddRaw (diagonal u) S N h z := by
  let r := Real.sqrt (1 - z ^ 2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hs' : 0 ≤ 1 - z ^ 2 := by nlinarith only [hz.1, hz.2]
  have he : r ^ 2 = 1 - z ^ 2 := Real.sq_sqrt hs'
  have hr' : r ≤ 1 := by nlinarith only [he, sq_nonneg z]
  have h₁ := (self_ak_odd_point u hu S N hs hs₀ hn hp hp' hk hr hr' h).2
  dsimp only at h₁
  rw [he, sub_sub_cancel] at h₁
  dsimp only [selfAKOddBound]
  rw [show Real.sqrt (1 - z ^ 2) ^ 2 = 1 - z ^ 2 from he]
  exact h₁.trans_eq (ak_odd_regroup _ _ _ _ _ _ _)

/-- Both sides of the angular comparison are continuous in height. -/
theorem self_ak_odd_continuous (u : Fin 6 → ℝ) (hu : (diagonal u).trace = 0)
    {S N : ℝ → 𝕄} {h : ℝ → ℝ}
    (cS : ContinuousOn S (Icc (-1) 1)) (cN : ContinuousOn N (Icc (-1) 1))
    (ch : ContinuousOn h (Icc (-1) 1))
    (hs : ∀ z ∈ Icc (-1 : ℝ) 1, (S z)ᵀ = S z)
    (hs₀ : ∀ z ∈ Icc (-1 : ℝ) 1, (S z).trace = 0)
    (hn : ∀ z ∈ Icc (-1 : ℝ) 1, (N z)ᵀ = -N z) (p : ℝ) :
    ContinuousOn (fun z => selfAKOddBound p (S z) (N z) (h z) z) (Icc (-1) 1) ∧
    ContinuousOn (fun z => selfAKOddRaw (diagonal u) (S z) (N z) (h z) z) (Icc (-1) 1) := by
  let s := fun z : ℝ => 1 - z ^ 2
  let r := fun z => Real.sqrt (s z)
  let t := fun z => r z * (26.775 + 3.519 * z ^ 2 - 0.14025 * (z ^ 2) ^ 2)
  let k := fun z : ℝ => 1 + 0.10 * z ^ 2
  let lam := fun z => 5.1 * k z ^ 2 - 4.5 * 0.68 * k z
  let D := fun z => r z * (39.6812 - 9.8865 * z ^ 2)
  let V₀ := fun z => 30.15375 * s z - 3.2385 * s z ^ 2 - 0.14025 * s z ^ 3
  let V := fun z => (-6) * lam z - D z + 0.75 * V₀ z
  let Vₙ := fun z => (-4) * lam z - D z + V₀ z
  let φ := fun z => 0.2374 - 3.033 * (1 - r z) + (1 - r z) ^ 2 *
    (6.065 - 8.278 * r z + 12.897 * r z ^ 2 + 0.473 * r z ^ 3 + 3.733 * r z ^ 4)
  have cs : Continuous s := continuous_const.sub (continuous_id.pow 2)
  have cr : Continuous r := cs.sqrt
  have ct : Continuous t := by unfold t; fun_prop
  have ck : Continuous k := by unfold k; fun_prop
  have cl : Continuous lam := by unfold lam; fun_prop
  have cd : Continuous D := by unfold D; fun_prop
  have cv : Continuous V₀ := by unfold V₀; fun_prop
  have cV : Continuous V := by unfold V; fun_prop
  have cVₙ : Continuous Vₙ := by unfold Vₙ; fun_prop
  have cφ : Continuous φ := by unfold φ; fun_prop
  have c₁ : Continuous (fun z => (6.94 - 6.70 * p + 0.60 * z ^ 2) * r z + φ z) := by fun_prop
  have c₂ : Continuous (fun z => 13 * r z + φ z) := by fun_prop
  have c₃ : Continuous (fun z => D z + 8.76 * p ^ 2 * r z) := by fun_prop
  have cn := self_ak_net_continuous (diagonal u) (diagonal_transpose u) hu
    cS cN ch ct.continuousOn hs hs₀ hn
  refine ⟨?_, ?_⟩
  · exact ((c₁.continuousOn.mul (cS.norm.pow 2)).add
      (c₂.continuousOn.mul (cN.norm.pow 2))).sub (c₃.continuousOn.mul (ch.pow 2))
  · exact (((cV.continuousOn.mul (cS.norm.pow 2)).add
      (cVₙ.continuousOn.mul (cN.norm.pow 2))).sub (cd.continuousOn.mul (ch.pow 2))).add
        (cr.continuousOn.mul cn)

end HarmonicMap
