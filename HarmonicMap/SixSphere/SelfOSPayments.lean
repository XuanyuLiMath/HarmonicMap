module

public import HarmonicMap.SixSphere.SelfOSInteraction
public import HarmonicMap.SixSphere.SelfGapProjection
public import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The even charges from the odd interaction

III.5F.1–2 of `main.tex`. Integrate (4G.1) with the signed height
law. Include the residual term of (AW2) on both sides.
-/

open Matrix MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The Frobenius pairing is continuous along the two matrix profiles. -/
theorem self_os_pair_continuous {F G : ℝ → 𝕄}
    (hf : ContinuousOn F (Icc (-1) 1)) (hg : ContinuousOn G (Icc (-1) 1)) :
    ContinuousOn (fun t => (F t * (G t)ᵀ).trace) (Icc (-1) 1) := by
  have he (M N : 𝕄) :
      (M * Nᵀ).trace = (‖M + N‖ ^ 2 - ‖M‖ ^ 2 - ‖N‖ ^ 2) / 2 := by
    rw [← self_ak_trace, transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      trace_add, trace_add, trace_add, self_ak_trace, self_ak_trace,
      ← trace_transpose (N * Mᵀ), transpose_mul, transpose_transpose]
    ring
  simp_rw [he]
  exact ((((hf.add hg).norm.pow 2).sub (hf.norm.pow 2)).sub (hg.norm.pow 2)).div_const _

/-- The mixed charges in (FI25) from the two first harmonic components. -/
theorem self_os_payments (a : 𝔼) (ha : ‖a‖ = 1) (S₀ : 𝕄) {S N A D : ℝ → 𝕄}
    (cs : ContinuousOn S (Icc (-1) 1)) (cn : ContinuousOn N (Icc (-1) 1))
    (ca : ContinuousOn A (Icc (-1) 1)) (cd : ContinuousOn D (Icc (-1) 1))
    {δ R L B : ℝ} (hr : 0 ≤ R) (hl : 0 ≤ L) (hb : 0 < B) (hb' : B ≤ 4.52)
    (hd : δ ^ 2 ≤ B) (hd' : δ ^ 2 ≤ 5.4 * R * L) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let I := fun t => 2 * δ * t * ((S t * (A t)ᵀ).trace + (N t * (D t)ᵀ).trace)
    let P := fun t => B * (t ^ 2 / 4) * ‖S t‖ ^ 2 + 1.55 * ‖N t‖ ^ 2
    let X := fun t => ‖S t‖ ^ 2
    let Y := fun t => ‖A t - S₀‖ ^ 2
    let Z := fun t => t ^ 2 * ‖D t‖ ^ 2
    Integrable I ν ∧ Integrable P ν ∧ Integrable X ν ∧ Integrable Y ν ∧ Integrable Z ν ∧
      (∫ t, I t ∂ν) + 5 * (∫ t, Y t ∂ν) ≤ (∫ t, P t ∂ν) +
        0.7104 * (R + L) * (∫ t, X t ∂ν) + (5 + 4 * δ ^ 2 / B) * (∫ t, Y t ∂ν) +
        2.92 * (∫ t, Z t ∂ν) + 0.544 * Real.sqrt (R * L) * ‖S₀‖ ^ 2 := by
  intro ν I P X Y Z
  have iI : Integrable I ν := self_pair_integrable a ha
    ((continuousOn_const.mul continuousOn_id).mul
      ((self_os_pair_continuous cs ca).add (self_os_pair_continuous cn cd)))
  have iP : Integrable P ν := self_pair_integrable a ha (by unfold P; fun_prop)
  have iX : Integrable X ν := self_pair_integrable a ha (cs.norm.pow 2)
  have iY : Integrable Y ν := self_pair_integrable a ha ((ca.sub continuousOn_const).norm.pow 2)
  have iZ : Integrable Z ν := self_pair_integrable a ha
    ((continuousOn_id.pow 2).mul (cd.norm.pow 2))
  have iQ : Integrable (fun t => t ^ 2) ν := self_pair_integrable a ha (continuousOn_id.pow 2)
  have hq : (∫ t, t ^ 2 ∂ν) = 1 / 7 :=
    (self_gap_projection a ha (f := id) continuousOn_id).2.2.1
  let c := 0.7104 * (R + L)
  let d := 4 * δ ^ 2 / B
  let e := 7 * 0.544 * Real.sqrt (R * L) * ‖S₀‖ ^ 2
  have hi : Integrable (fun t => P t + c * X t) ν := iP.add (iX.const_mul c)
  have hj : Integrable (fun t => P t + c * X t + d * Y t) ν := hi.add (iY.const_mul d)
  have hk : Integrable (fun t => P t + c * X t + d * Y t + 2.92 * Z t) ν :=
    hj.add (iZ.const_mul 2.92)
  have h : (∫ t, I t ∂ν) ≤
      ∫ t, P t + c * X t + d * Y t + 2.92 * Z t + e * t ^ 2 ∂ν := by
    refine integral_mono iI (hk.add (iQ.const_mul e)) fun t => ?_
    unfold I P c X d Y Z e
    exact (self_os_interaction (S t) (N t) (A t) (D t) S₀ t hr hl hb hb' hd hd').trans
      (le_of_eq (by ring))
  rw [integral_add hk (iQ.const_mul e), integral_add hj (iZ.const_mul 2.92),
    integral_add hi (iY.const_mul d), integral_add iP (iX.const_mul c),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, hq] at h
  refine ⟨iI, iP, iX, iY, iZ, ?_⟩
  unfold c d e at h
  linarith only [h]

end HarmonicMap
