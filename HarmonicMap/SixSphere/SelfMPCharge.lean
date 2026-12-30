module

public import HarmonicMap.SixSphere.SelfMPPair
public import HarmonicMap.SixSphere.SelfMPTail
import Mathlib.Tactic.Linarith

/-!
# Completing the square on the radial tail

III.6B.4 of `main.tex`. Test the residual norm with the source plus twice
the tail coefficient times the centered profile.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Complete the tail square for any positive coefficient. -/
theorem self_mp_complete (a : 𝔼) (ha : ‖a‖ = 1)
    {W F : ℝ → ℝ} (hw : ContinuousOn W (Icc (-1) 1)) (hf : ContinuousOn F (Icc (-1) 1))
    {J : ℝ} (hj : 0 < J) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (-(selfMOTail ν F / (4 * J)) ≤ J * selfMOTail ν W + selfMPPair ν F W) := by
  intro ν
  have hc : ContinuousOn (fun z => F z + 2 * J * W z) (Icc (-1) 1) :=
    hf.add (continuousOn_const.mul hw)
  have h : 0 ≤ selfMOTail ν (fun z => F z + 2 * J * W z) := self_mp_tail a ha hc
  rw [self_mp_shift a ha hf hw] at h
  rw [← neg_div, div_le_iff₀ (mul_pos (by norm_num) hj)]
  linarith only [h]

/-- Shift the tail by the constant part of the full mode and retain its positive price. -/
theorem self_mp_charge (a : 𝔼) (ha : ‖a‖ = 1)
    {W F : ℝ → ℝ} (hw : ContinuousOn W (Icc (-1) 1)) (hf : ContinuousOn F (Icc (-1) 1))
    {Z t : ℝ} (hz : 0 < Z) (ht : 0 ≤ t) (d : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let K := fun z => F z + 100.8 * t * d
    50.4 * t * selfMOTail ν (fun _ => 1) * d ^ 2 -
        selfMOTail ν K / (4 * (Z + 38.72 * t)) ≤
      (Z - 11.68 * t) * selfMOTail ν W + selfMPPair ν F W +
        50.4 * t * selfMOTail ν (fun z => W z + d) := by
  intro ν K
  let I := fun _ : ℝ => (1 : ℝ)
  have hi : ContinuousOn I (Icc (-1) 1) := continuousOn_const
  have hk : ContinuousOn K (Icc (-1) 1) := hf.add continuousOn_const
  have hj : 0 < Z + 38.72 * t := add_pos_of_pos_of_nonneg hz
    (mul_nonneg (by norm_num) ht)
  have e := self_mp_shift a ha hw hi d
  have f := self_mp_pair a ha hw hf hi (100.8 * t * d)
  simp only [I, mul_one] at e f
  have h : -(selfMOTail ν K / (4 * (Z + 38.72 * t))) ≤
      (Z + 38.72 * t) * selfMOTail ν W + selfMPPair ν K W :=
    self_mp_complete a ha hw hk hj
  rw [self_mp_swap ν K W, show selfMPPair ν W K =
    selfMPPair ν W F + 100.8 * t * d * selfMPPair ν W (fun _ => 1) from f,
    self_mp_swap ν W F] at h
  rw [e]
  linarith only [h]

end HarmonicMap
