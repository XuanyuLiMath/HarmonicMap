module

public import HarmonicMap.SixSphere.SelfCylBase
public import HarmonicMap.SixSphere.SelfCylTailFour
import HarmonicMap.SixSphere.SelfAWProjection

/-!
# Contributions of the weak round degrees in (WH12)

III.2A.1 and III.4E.3 of `main.tex`. Split the right side of the
neighboring-pair comparison into the costs supplied by the
cylindrical and the spherical forms.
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
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- Remove the terms accounted for by the spherical comparison. -/
theorem self_cyl_separate {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {s : ℝ} (hs : 0 ≤ s) :
    let I := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let a' := f (Fin.last 6)
    let ρ := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let y := fun (t : ℝ) (w : 𝔽) => (⟪u (I (ρ t • w) + t • a), a'⟫ : ℝ)
    let E := fun i z => harmonicProj 5 i (fun η : 𝕋 => (y z η + y (-z) (-(η : 𝔽))) / 2)
    let O := fun i z => harmonicProj 5 i (fun η : 𝕋 => (y z η - y (-z) (-(η : 𝔽))) / 2)
    let V := fun n t => harmonicProj 5 n (fun η : 𝕋 => y t η)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let w := fun z => 22.49 + 53.31 * (1 - z ^ 2) + 9.34 / (1 - z ^ 2) - 14 * ρ z
    let v := fun n z => ‖V n z‖ ^ 2
    let P := fun k z => ∑' i, v (i + k) z
    let A := fun z => selfWDHO (z ^ 2) s * ‖E 1 z‖ ^ 2 + selfWDHE (z ^ 2) * ‖O 1 z‖ ^ 2
    let B := fun z => w z * (‖E 2 z‖ ^ 2 + ‖O 2 z‖ ^ 2)
    let G₁ := fun z => (12 / ρ z ^ 2 - 11.26) * ‖E 2 z‖ ^ 2
    let G₂ := fun z => (8 / ρ z ^ 2 - 2) * ‖O 2 z‖ ^ 2
    let U := fun z => A z + B z + 36 * ‖O 2 z‖ ^ 2 + s * (G₁ z + G₂ z) +
      (16.85 + 36 * s) * ‖E 3 z‖ ^ 2 + (16.85 + 14 * s) * ‖O 3 z‖ ^ 2
    let H := fun z => (27.5 + 34 * s) * v 4 z + (45 + 34 * s) * P 5 z
    Integrable G₁ ν → Integrable G₂ ν →
    Integrable A ν ∧ Integrable (fun z => w z * v 2 z) ν ∧
    (∫ z, U z ∂ν) + (∫ z, H z ∂ν) =
      (∫ z, A z ∂ν) + (∫ z, w z * v 2 z ∂ν) + 36 * (∫ z, ‖O 2 z‖ ^ 2 ∂ν) +
        (16.85 * (∫ z, v 3 z ∂ν) + 27.5 * (∫ z, v 4 z ∂ν) + 45 * (∫ z, P 5 z ∂ν)) +
        (s * ((∫ z, G₁ z ∂ν) + ∫ z, G₂ z ∂ν) + 36 * s * (∫ z, ‖E 3 z‖ ^ 2 ∂ν) +
          14 * s * (∫ z, ‖O 3 z‖ ^ 2 ∂ν) + 34 * s * (∫ z, P 4 z ∂ν)) := by
  intro I a a' ρ y E O V ν w v P A B G₁ G₂ U H ig₁ ig₂
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have ce (n : ℕ) : ContinuousOn (fun z => ‖E n z‖ ^ 2) (Icc (-1) 1) :=
    (self_wd_parity_continuous hu e f n).1.norm.pow 2
  have co (n : ℕ) : ContinuousOn (fun z => ‖O n z‖ ^ 2) (Icc (-1) 1) :=
    (self_wd_parity_continuous hu e f n).2.1.norm.pow 2
  obtain ⟨h₁, h₂⟩ := self_wd_fee_integral a ha hs (ce 1) (co 1)
  have ia : Integrable A ν := h₁.add h₂
  obtain ⟨iw, ib, hw, h₃⟩ := self_cyl_base hu e f
  obtain ⟨ip, -, hp⟩ := self_cyl_tail_four hu e f
  change (∫ z, B z ∂ν) = ∫ z, w z * v 2 z ∂ν at hw
  change (∫ z, ‖E 3 z‖ ^ 2 ∂ν) + (∫ z, ‖O 3 z‖ ^ 2 ∂ν) = ∫ z, v 3 z ∂ν at h₃
  change (∫ z, P 4 z ∂ν) = (∫ z, v 4 z ∂ν) + ∫ z, P 5 z ∂ν at hp
  have iv : Integrable (v 4) ν :=
    self_pair_integrable a ha ((self_aw_projection hu e a' 4).1.norm.pow 2)
  refine ⟨ia, iw, ?_⟩
  rw [← hw, ← h₃, hp]
  exact self_cyl_strip s ia ib (self_pair_integrable a ha (co 2)) ig₁ ig₂
    (self_pair_integrable a ha (ce 3)) (self_pair_integrable a ha (co 3)) iv (ip 4)

end HarmonicMap
