module

public import HarmonicMap.SixSphere.SelfWDRadial
public import HarmonicMap.SixSphere.SelfWDFrame
public import HarmonicMap.SixSphere.SelfWJRadial
import HarmonicMap.SixSphere.DegreeSums
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The integrated bound in the singular frame

III.4E.4 of `main.tex`. Insert the two parts of the same
quadratic moment and mean. The budget used for these
terms is (MB4), exported by the frame conclusion of `SelfG19`.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- The weak degree-two and adjacent comparison with matched link data. -/
theorem self_wd_matched {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (α₀ : Fin 7 → ℝ) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (hl : ℓ ≤ 0.10) (hα : α₀ (Fin.last 6) ^ 2 = firstHarmonicMass u * ℓ) :
    let I := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let a' := f (Fin.last 6)
    let ρ := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let y := fun (t : ℝ) (w : 𝔽) => (⟪u (I (ρ t • w) + t • a), a'⟫ : ℝ)
    let M₀ := 75 * Real.pi / 256
    let ρ₀ := (∑ i : Fin 6, α₀ i.castSucc) / 6
    let S₀ := (Real.sqrt 6 / (7 * M₀)) • Matrix.diagonal (fun i : Fin 6 => α₀ i.castSucc - ρ₀)
    let p := 52 * ‖S₀‖ / 6.85
    let B := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let P : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let b := P B
    let m := P (sphereAverage u)
    let β := (⟪B, a'⟫ : ℝ)
    let Y := 10 * (⟪sphereAverage u, a'⟫ + 0.2 * β)
    let α := α₀ (Fin.last 6)
    let v := m + (0.2 : ℝ) • b
    let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
    let J := fun t => selfWJCoeffB (ρ t) • b + selfWJCoeffV (ρ t) • v
    let τ := 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let x := fun z : ℝ => z ^ 2
    let R := selfWRSixR β Y
    let l := α ^ 2
    let D := fun z => selfWRSixD β Y (x z)
    let C := fun z => selfWRFourC β Y (x z)
    let qE := fun z => (31 - 20 * x z + 18 * x z ^ 2 - 6.5 * x z ^ 3) * R +
      (395 - 76.5 * x z) * l * x z
    let qO := fun z => (70 - 47 * x z + 29 * x z ^ 2 - 6 * x z ^ 3) * R +
      (417 - 134.5 * x z) * l * x z
    let Q := fun z => 62.5 * ‖j‖ * (Real.sqrt (α ^ 2 * z ^ 2) + 0.369 * Real.sqrt R)
    let Z := fun z => Q z ^ 2 / 8
    let E := fun i z => harmonicProj 5 i (fun η : 𝕋 => (y z η + y (-z) (-(η : 𝔽))) / 2)
    let O := fun i z => harmonicProj 5 i (fun η : 𝕋 => (y z η - y (-z) (-(η : 𝔽))) / 2)
    let V := fun n t => harmonicProj 5 n (fun η : 𝕋 => y t η)
    let T := fun t => 1 / 2 * (∫ η : 𝕋, ⟪(η : 𝔽), J t⟫ * y t η ^ 2 ∂σ) -
      ⟪sphereMul 5 (J t) (V 0 t), V 1 t⟫
    let H := fun t => (27.5 + 34 * τ) * ‖V 4 t‖ ^ 2 +
      (45 + 34 * τ) * (∑' i, ‖V (i + 5) t‖ ^ 2)
    let A := fun z => ρ z * ((qE z + 37 * p ^ 2) * ‖E 2 z‖ ^ 2 +
      (qO z + 52 * p ^ 2) * ‖O 2 z‖ ^ 2)
    let M := fun z => ‖E 2 z‖ ^ 2 + ‖O 2 z‖ ^ 2
    let L := fun z => A z + (D z + 2.625 + 2.15) * M z -
      2 * α * z * C z * ⟪E 2 z, O 2 z⟫ + Z z * M z
    let U := fun z => selfWDHO (x z) τ * ‖E 1 z‖ ^ 2 + selfWDHE (x z) * ‖O 1 z‖ ^ 2 +
      (22.49 + 53.31 * (1 - x z) + 9.34 / (1 - x z) - 14 * ρ z) * M z + 36 * ‖O 2 z‖ ^ 2 +
      τ * ((12 / ρ z ^ 2 - 11.26) * ‖E 2 z‖ ^ 2 + (8 / ρ z ^ 2 - 2) * ‖O 2 z‖ ^ 2) +
      (16.85 + 36 * τ) * ‖E 3 z‖ ^ 2 + (16.85 + 14 * τ) * ‖O 3 z‖ ^ 2
    p < 1 →
    (0.15 * ‖B‖ ^ 2 + 6.5 * ‖sphereAverage u‖ ^ 2) / 0.03857 ≤
      min (1 - 0.429 * p ^ 2) (1.825 - 1.568 * p ^ 2) - 1.63 * (firstHarmonicMass u * ℓ) →
    Integrable T ν ∧ Integrable L ν ∧ Integrable U ν ∧ Integrable H ν ∧
      |∫ z, T z ∂ν| + (∫ z, L z ∂ν) ≤ (∫ z, U z ∂ν) + ∫ z, H z ∂ν := by
  intro I a a' ρ y M₀ ρ₀ S₀ p B P b m β Y α v j J τ ν x R l D C qE qO Q Z E O V T H A M L U hp hb
  obtain ⟨hfull, -, -, h₁, hNN⟩ := degreeMass_sums hu
  have hs : firstHarmonicMass u ≤ 1 := h₁.ge.trans (le_hasSum hfull 1 fun i _ => hNN i)
  have h₇ : α ^ 2 ≤ 0.10 :=
    hα.trans_le ((mul_le_mul_of_nonneg_right hs hℓ).trans (by rwa [one_mul]))
  have hp₀ : 0 ≤ p := by unfold p; positivity
  have hp' : p ^ 2 ≤ 1 := by nlinarith only [hp, hp₀]
  rw [← hα] at hb
  exact self_wd_radial hu e f m b β Y α p h₇ hp' (self_wd_frame f B (sphereAverage u) hb)

end HarmonicMap
