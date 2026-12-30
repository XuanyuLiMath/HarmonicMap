module

public import HarmonicMap.Defs.SelfAK
public import HarmonicMap.SixSphere.SelfAKCubic
public import HarmonicMap.SixSphere.SelfAKContinuous
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# The two angular integrals in the odd cost

III.5A.2 of `main.tex`. Use a continuous expression in the coefficients for
the part remaining after completing the cubic square.
-/

open MeasureTheory Metric Matrix Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The two angular integrals in the odd cost expressed in matrix coordinates. -/
theorem self_ak_net (T S N : 𝕄) (ht : Tᵀ = T) (ht₀ : T.trace = 0)
    (hs : Sᵀ = S) (hs₀ : S.trace = 0) (hn : Nᵀ = -N) (h t : ℝ) :
    let M := (Real.sqrt 24 / 4) • T
    let m := fun A D : 𝕄 => (A * M * Dᵀ).trace
    let P := S + N - (h / Real.sqrt 6) • (1 : 𝕄)
    let I := ∫ η : 𝕋, ‖selfAKProduct T P η‖ ^ 2 ∂σ
    selfAKNet T S N h t =
      (1 + 0.3 * t / 155) * m S S + 2 * (1 - 0.25 * t / 155) * m N S + m N N -
        (1 + 0.75 * t / 155) * h * (T * Sᵀ).trace - I / 155 - 3 / (16 * 155) * t ^ 2 * ‖S‖ ^ 2 := by
  intro M m P I
  have hJ : (∫ η : 𝕋, selfAKTheta T η * ⟪selfAKLinear P η, selfAKLinear P η⟫ ∂σ) =
      m S S + 2 * m N S + m N N - h * (T * Sᵀ).trace :=
    (self_ak_angular T S N S ht ht₀ hs hs₀ hn hs hs₀ h).1
  have hC : (∫ η : 𝕋, ‖selfAKCubic T P S (-t / 4) η‖ ^ 2 ∂σ) =
      I + 2 * (-t / 4) * (0.6 * m S S - m N S - 1.5 * h * (T * Sᵀ).trace) +
        3 * (-t / 4) ^ 2 * ‖S‖ ^ 2 :=
    (self_ak_cubic T S N S ht ht₀ hs hs₀ hn hs hs₀ h (-t / 4)).2
  dsimp only [selfAKNet]
  rw [hJ, hC]
  ring

/-- Stated once for its uses here and in `SelfAKEvenContinuous`, `SelfOSPayments`. -/
theorem self_ak_trace_continuous {U V : ℝ → 𝕄}
    (hu : ContinuousOn U (Icc (-1) 1)) (hv : ContinuousOn V (Icc (-1) 1)) :
    ContinuousOn (fun z => (U z * (V z)ᵀ).trace) (Icc (-1) 1) := by
  have hc : Continuous (fun p : 𝕄 × 𝕄 => (p.1 * p.2ᵀ).trace) :=
    (continuous_fst.matrix_mul continuous_snd.matrix_transpose).matrix_trace
  exact hc.comp_continuousOn (hu.prodMk hv)

/-- The odd angular cost is continuous in height for continuous coefficient profiles. -/
theorem self_ak_net_continuous (T : 𝕄) (ht : Tᵀ = T) (ht₀ : T.trace = 0)
    {S N : ℝ → 𝕄} {h t : ℝ → ℝ}
    (cS : ContinuousOn S (Icc (-1) 1)) (cN : ContinuousOn N (Icc (-1) 1))
    (ch : ContinuousOn h (Icc (-1) 1)) (ct : ContinuousOn t (Icc (-1) 1))
    (hs : ∀ z ∈ Icc (-1 : ℝ) 1, (S z)ᵀ = S z)
    (hs₀ : ∀ z ∈ Icc (-1 : ℝ) 1, (S z).trace = 0)
    (hn : ∀ z ∈ Icc (-1 : ℝ) 1, (N z)ᵀ = -N z) :
    ContinuousOn (fun z => selfAKNet T (S z) (N z) (h z) (t z)) (Icc (-1) 1) := by
  let M := (Real.sqrt 24 / 4) • T
  let P := fun z => S z + N z - (h z / Real.sqrt 6) • (1 : 𝕄)
  let I := fun z => ∫ η : 𝕋, ‖selfAKProduct T (P z) η‖ ^ 2 ∂σ
  have cP : ContinuousOn P (Icc (-1) 1) :=
    (cS.add cN).sub ((ch.div_const _).smul continuousOn_const)
  have cI : ContinuousOn I (Icc (-1) 1) :=
    (self_ak_projection_continuous T ht ht₀).comp_continuousOn cP
  have cSM : ContinuousOn (fun z => S z * M) (Icc (-1) 1) := cS.mul continuousOn_const
  have cNM : ContinuousOn (fun z => N z * M) (Icc (-1) 1) := cN.mul continuousOn_const
  have cT : ContinuousOn (fun _ : ℝ => T) (Icc (-1) 1) := continuousOn_const
  have c₁ := self_ak_trace_continuous cSM cS
  have c₂ := self_ak_trace_continuous cNM cS
  have c₃ := self_ak_trace_continuous cNM cN
  have c₄ := self_ak_trace_continuous cT cS
  have cc : ContinuousOn (fun z => (1 + 0.3 * t z / 155) * (S z * M * (S z)ᵀ).trace +
      2 * (1 - 0.25 * t z / 155) * (N z * M * (S z)ᵀ).trace + (N z * M * (N z)ᵀ).trace -
        (1 + 0.75 * t z / 155) * h z * (T * (S z)ᵀ).trace - I z / 155 -
          3 / (16 * 155) * t z ^ 2 * ‖S z‖ ^ 2) (Icc (-1) 1) := by fun_prop
  exact cc.congr fun z hz =>
    self_ak_net T (S z) (N z) ht ht₀ (hs z hz) (hs₀ z hz) (hn z hz) (h z) (t z)

end HarmonicMap
