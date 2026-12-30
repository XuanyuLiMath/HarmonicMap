module

public import HarmonicMap.SixSphere.SelfAWTwoLink
import HarmonicMap.SixSphere.SelfWDParityContinuous
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.FunProp

/-!
# Separating the strong terms of the degree-two comparison

III.4C.3 and III.4G.4 of `main.tex`. The sign of the antipodal
map in angular degree two is positive. The two height projections
in the cost of (AW2) therefore give precisely (4C.7).
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼

/-- Extract the strong cost of (AW2) and leave the two parity terms of (4C.7). -/
theorem self_wz_two_strong {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let X := fun (t : ℝ) (η : 𝕋) => B (r t • (η : 𝔽)) + t • a
    let w := fun t η => (⟪u (X t η), f (Fin.last 6)⟫ : ℝ)
    let V := fun t => harmonicProj 5 2 (w t)
    let b₁ := fun t (i : Fin 6) (η : 𝕋) => (⟪u (X t η), f i.castSucc⟫ : ℝ) - (η : 𝔽) i
    let q := fun (n : ℕ) t => ∑ i, degreeStep 5 2 i (harmonicProj 5 n (b₁ t i))
    let L := fun t => (2 : ℝ) • q 1 t
    let D := fun t => (Real.sqrt 3 / 2)⁻¹ • q 3 t
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let M₀ := 75 * Real.pi / 256
    let ρ := (∑ i : Fin 6, α i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • Matrix.diagonal (fun i : Fin 6 => α i.castSucc - ρ)
    let k := 54 * ‖S₀‖
    let p := 52 * ‖S₀‖ / 6.85
    let ψ := harmonicProj 5 2 (fun η : 𝕋 => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin S₀ η⟫)
    let θ := NormedSpace.normalize ψ
    let b₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let β := ⟪b₀, f (Fin.last 6)⟫
    let Y := 10 * (⟪sphereAverage u, f (Fin.last 6)⟫ + 0.2 * β)
    let x := fun z : ℝ => z ^ 2
    let R := selfWRSixR β Y
    let l := α (Fin.last 6) ^ 2
    let qE := fun z => (31 - 20 * x z + 18 * x z ^ 2 - 6.5 * x z ^ 3) * R +
      (395 - 76.5 * x z) * l * x z
    let qO := fun z => (70 - 47 * x z + 29 * x z ^ 2 - 6 * x z ^ 3) * R +
      (417 - 134.5 * x z) * l * x z
    let S₀' := fun z : ℝ =>
      let S := (1 / 2 : ℝ) • (L z - L (-z))
      let R₁ := (1 / 2 : ℝ) • (L z + L (-z)) - (k / 54) • θ
      let Q := (1 / 2 : ℝ) • (D z + D (-z))
      let T := (1 / 2 : ℝ) • (D z - D (-z))
      1.30 * r z * ‖S‖ ^ 2 + 5 * ‖R₁‖ ^ 2 + 11 * (‖Q‖ ^ 2 + ‖T‖ ^ 2)
    let H := fun z : ℝ =>
      let U := (1 / 2 : ℝ) • (V z + V (-z))
      let W := (1 / 2 : ℝ) • (V z - V (-z))
      S₀' z + r z * ((qE z + 37 * p ^ 2) * ‖U‖ ^ 2 + (qO z + 52 * p ^ 2) * ‖W‖ ^ 2)
    let y := fun (z : ℝ) (η : 𝔽) => (⟪u (B (r z • η) + z • a), f (Fin.last 6)⟫ : ℝ)
    let E₂ := fun z => harmonicProj 5 2 (fun η : 𝕋 => (y z η + y (-z) (-(η : 𝔽))) / 2)
    let O₂ := fun z => harmonicProj 5 2 (fun η : 𝕋 => (y z η - y (-z) (-(η : 𝔽))) / 2)
    let A := fun z => r z * ((qE z + 37 * p ^ 2) * ‖E₂ z‖ ^ 2 +
      (qO z + 52 * p ^ 2) * ‖O₂ z‖ ^ 2)
    Integrable S₀' ν ∧ (∫ z, H z ∂ν) = (∫ z, S₀' z ∂ν) + ∫ z, A z ∂ν := by
  intro B a r X w V b₁ q L D ν M₀ ρ S₀ k p ψ θ b₀ β Y x R l qE qO S₀' H y E₂ O₂ A
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have iH : Integrable H ν := (self_aw_two_link hu hA).2.2.2.1
  obtain ⟨he, ho, hp⟩ := self_wd_parity_continuous hu e f 2
  have cr : Continuous r := by unfold r; fun_prop
  have ce : Continuous (fun z => qE z + 37 * p ^ 2) := by unfold qE x; fun_prop
  have co : Continuous (fun z => qO z + 52 * p ^ 2) := by unfold qO x; fun_prop
  have iA : Integrable A ν := self_pair_integrable a ha (cr.continuousOn.mul
    ((ce.continuousOn.mul (he.norm.pow 2)).add (co.continuousOn.mul (ho.norm.pow 2))))
  have h : H =ᵐ[ν] fun z => S₀' z + A z := by
    filter_upwards [(self_angular_poles a ha).1] with z hz
    have h' : E₂ z = (1 / 2 : ℝ) • (V z + V (-z)) ∧
        O₂ z = (1 / 2 : ℝ) • (V z - V (-z)) := by
      simpa only [show (-1 : ℝ) ^ 2 = 1 by rw [neg_sq, one_pow], one_smul] using
        hp z (abs_le.mp ((sq_le_one_iff_abs_le_one z).mp (sub_pos.mp hz).le))
    unfold A
    rw [h'.1, h'.2]
  have iS : Integrable S₀' ν := (iH.sub iA).congr (by
    filter_upwards [h] with z hz
    rw [Pi.sub_apply, hz, add_sub_cancel_right])
  exact ⟨iS, (integral_congr_ae h).trans (integral_add iS iA)⟩

end HarmonicMap
