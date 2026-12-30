module

public import HarmonicMap.SixSphere.SelfWZKinetic
public import HarmonicMap.SixSphere.SelfWZMass
public import HarmonicMap.SixSphere.SelfWZSplit
public import HarmonicMap.SixSphere.SelfAWDiagonalRadial
import HarmonicMap.SixSphere.SelfAWFourProfiles
import HarmonicMap.SixSphere.SelfAWDiagonalParity
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A lower bound on the signed diagonal

III.4G.4 of `main.tex`. Keep all angular gradient terms of (4C.2)
together for Section 4E.1, including the mass at the first degree.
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

private theorem wz_mean (z d y : ℝ) :
    (selfWRBc + 1.14 * (1 - z ^ 2) + selfWRSigma / (1 - z ^ 2)) * d ^ 2 +
      selfWRPotential z * y ^ 2 = selfWRForm z d y := by
  unfold selfWRForm
  ring

/-- (4C.2) before applying the estimate for the centered multiplier. -/
theorem self_wz_point {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (β Y₀ α : ℝ) :
    let I := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let b := f (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let F := fun t w => I (r t • w) + t • a
    let w := fun ξ => (⟪u ξ, b⟫ : ℝ)
    let y := fun t η => w (F t η)
    let D := fun t (η : 𝕋) => (⟪conformalField u a (F t η), b⟫ : ℝ)
    let G := fun t (η : 𝕋) => gradNormSq (homExt (y t)) η
    let H := fun t (η : 𝕋) => gradNormSq (homExt w) (F t η)
    let M := fun t => (∫ η : 𝕋, y t η ^ 2 ∂σ) - (∫ η : 𝕋, y t η ∂σ) ^ 2
    let Y := fun n t => harmonicProj 5 n (fun η : 𝕋 => y t η)
    let X := fun n t => harmonicProj 5 (n + 1) (D t)
    let E := fun t (η : 𝕋) => (y t η + y (-t) (-(η : 𝔽))) / 2
    let O := fun t (η : 𝕋) => (y t η - y (-t) (-(η : 𝔽))) / 2
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun z : ℝ => 1 - z ^ 2
    let B := fun z => selfWRBc + 1.14 * s z
    let A := fun z : ℝ =>
      5 / 4 * (4 * 1.69 ^ 2 - 2.25 * 0.68 ^ 2 - 1.69 ^ 2 / 11) + 1.14 * (1 - 7 * z ^ 2)
    let W := fun z : ℝ => selfWRSixD β Y₀ (z ^ 2)
    let C := fun z : ℝ => selfWRFourC β Y₀ (z ^ 2)
    let k := fun z => 2 * α * z * C z
    let R := fun z => ∫ η, B z * D z η ^ 2 + A z * G z η + selfWRSigma * H z η +
      selfWRPotential z * y z η ^ 2 ∂σ
    let L := fun z => selfWRForm z (∫ η, D z η ∂σ) (∫ η : 𝕋, y z η ∂σ)
    let P := fun z => (W z + 2.625 + 2.15) * M z
    let J := fun z => k z * ((M z - M (-z)) / 4)
    let J₁ := fun z => (A z + selfWRSigma / s z) * (∫ η, G z η ∂σ) + selfWRPotential z * M z
    let H₁ := fun z => (selfWRPotential z + 5 * (A z + selfWRSigma / s z)) * ‖Y 1 z‖ ^ 2
    let D₂ := fun z => (B z + selfWRSigma / s z) * ‖X 1 z‖ ^ 2
    let T₁ := fun z => (B z + selfWRSigma / s z) * ‖X 0 z‖ ^ 2 +
      (selfWRPotential z + 5 * (A z + selfWRSigma / s z) - W z - 2.625 - 2.15) * ‖Y 1 z‖ ^ 2 +
      k z * ⟪harmonicProj 5 1 (E z), harmonicProj 5 1 (O z)⟫
    let P₂ := fun z => (W z + 2.625 + 2.15) * ‖Y 2 z‖ ^ 2 -
      k z * ⟪harmonicProj 5 2 (E z), harmonicProj 5 2 (O z)⟫
    let V₃ := fun z => ∑' i : ℕ, ‖Y (i + 3) z‖ ^ 2
    let P₃ := fun z => (W z + 2.625 + 2.15) * V₃ z - k z * ((V₃ z - V₃ (-z)) / 4)
    ∀ᵐ z ∂ν, T₁ z + J₁ z - H₁ z + D₂ z ≤ R z - L z - P z + J z + P₂ z + P₃ z := by
  intro I a b r F w y D G H M Y X E O ν s B A W C k R L P J J₁ H₁ D₂ T₁ P₂ V₃ P₃
  have hy (z : ℝ) (hz : z ^ 2 ≤ 1) : ContDiffOn ℝ ∞ (homExt (y z)) {0}ᶜ :=
    ((self_aw_four_profiles hu e f).2.2.2 z hz).inner ℝ contDiffOn_const
  filter_upwards [(self_angular_poles a (e.norm_eq_one _)).1] with z hz
  have hs : 0 < s z := hz
  have hb : 0 ≤ B z + selfWRSigma / s z :=
    add_nonneg (add_nonneg (by norm_num [selfWRBc]) (mul_nonneg (by norm_num) hs.le))
      (div_nonneg (by norm_num [selfWRSigma]) hs.le)
  have h₁ := hy z (sub_pos.mp hz).le
  have h₂ := hy (-z) (by rw [neg_sq]; exact (sub_pos.mp hz).le)
  have hd : (B z + selfWRSigma / s z) * ‖X 0 z‖ ^ 2 + D₂ z + J₁ z ≤ R z - L z := by
    unfold L
    rw [← wz_mean]
    exact self_wz_kinetic hu e f z hz (A z) (B z) selfWRSigma (selfWRPotential z) hb
  exact self_wz_split hd (self_wz_mass (continuous_sphere_restrict h₁.continuousOn))
    (self_wz_mass (continuous_sphere_restrict h₂.continuousOn))
    (self_aw_diagonal_parity h₁ h₂ 1) (self_aw_diagonal_parity h₁ h₂ 2)

end HarmonicMap
