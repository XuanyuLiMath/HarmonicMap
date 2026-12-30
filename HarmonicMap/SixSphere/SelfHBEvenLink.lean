module

public import HarmonicMap.SixSphere.SelfHBEven
public import HarmonicMap.SixSphere.SelfECProfile
import HarmonicMap.SixSphere.SelfHBContinuous
import HarmonicMap.SixSphere.SelfOCHeight
import Mathlib.Tactic.Ring

/-!
# The even degree-two form on the smooth link

III.5H.1 and III.6A.1 of `main.tex`. Add the spherical charge to (HB)
and subtract the degree-two cost of (EC2). The resulting integral
contains the full form (EC3), including the tangential gain.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1

/-- The integrated even quadratic identity, with all four costs integrable. -/
theorem self_hb_even_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (p g δ c : ℝ) :
    let ι := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun z : ℝ => 1 - z ^ 2
    let r := fun z => Real.sqrt (s z)
    let Z := fun z (w : 𝔽) => ι (r z • w) + z • a
    let q := fun z w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪u (Z z w), f k.castSucc⟫ : ℝ)) - w
    let d := fun z w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪conformalField u a (Z z w), f k.castSucc⟫ : ℝ))
    let F := fun z w => (1 / 2 : ℝ) • (q z w + (1 : ℝ) • q (-z) w)
    let D := fun z w => (1 / 2 : ℝ) • (d z w - (1 : ℝ) • d (-z) w)
    let B := fun z k => harmonicProj 5 2 (fun η : 𝕋 => F z η k)
    let T := fun z k => harmonicProj 5 2 (fun η : 𝕋 => D z η k)
    let L := fun z => (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (B z k))
    let M := fun z => ∑ k, ‖B z k‖ ^ 2
    let U := fun z => ∑ k, ‖T z k‖ ^ 2
    let A := fun z => 0.30 * U z + 3.1 * (M z - 0.5 * ‖L z‖ ^ 2)
    let H := fun z => selfHBForm false p (r z) (B z) (T z)
    let R := fun z => (g + δ) * ((12 / s z - 1.52 - c) * M z + U z / s z)
    let E := fun z => (1.60 * g / s z + 0.80) * A z
    let C := fun z => selfECForm p (r z) g δ c (B z) (T z)
    Integrable H ν ∧ Integrable R ν ∧ Integrable E ν ∧ Integrable C ν ∧
      (∫ z, H z ∂ν) + (∫ z, R z ∂ν) - (∫ z, E z ∂ν) = ∫ z, C z ∂ν := by
  intro ι a ν s r Z q d F D B T L M U A H R E C
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have cb : ContinuousOn B (Icc (-1) 1) := (self_ec_profile hu e f 1 2).1
  have ct : ContinuousOn T (Icc (-1) 1) := (self_ec_profile hu e f 1 2).2.1
  have cm : ContinuousOn M (Icc (-1) 1) :=
    continuousOn_finsetSum _ fun k _ => (continuousOn_pi.mp cb k).norm.pow 2
  have cu : ContinuousOn U (Icc (-1) 1) :=
    continuousOn_finsetSum _ fun k _ => (continuousOn_pi.mp ct k).norm.pow 2
  have iH : Integrable H ν := self_pair_integrable a ha (self_hb_continuous false p cb ct)
  have iE : Integrable E ν := self_ec_quadratic a ha g cb ct
  have iM : Integrable (fun z => (12 / s z - 1.52 - c) * M z) ν := by
    refine (self_ec_radial a ha 12 (-1.52 - c) cm).congr (Filter.Eventually.of_forall fun z => ?_)
    change (12 / s z + (-1.52 - c)) * M z = (12 / s z - 1.52 - c) * M z
    ring
  have iR : Integrable R ν := (iM.add (self_oc_inverse a ha cu)).const_mul (g + δ)
  have he : (fun z => H z + R z - E z) =ᵐ[ν] C := by
    filter_upwards [(self_angular_poles a ha).1] with z hz
    have h := self_hb_even p (r z) g δ c (B z) (T z)
    dsimp only at h
    rw [show r z ^ 2 = s z from Real.sq_sqrt hz.le] at h
    exact h
  have iHR : Integrable (fun z => H z + R z) ν := iH.add iR
  have hi : Integrable (fun z => H z + R z - E z) ν := iHR.sub iE
  refine ⟨iH, iR, iE, hi.congr he, ?_⟩
  rw [← integral_add iH iR, ← integral_sub iHR iE]
  exact integral_congr_ae he

end HarmonicMap
