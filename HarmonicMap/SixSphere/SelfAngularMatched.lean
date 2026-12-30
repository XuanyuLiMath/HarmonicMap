module

public import HarmonicMap.SixSphere.SelfAngularInput
public import HarmonicMap.SixSphere.SelfAngularMatrixMean
public import HarmonicMap.SixSphere.SelfAngularCoordinates
public import HarmonicMap.SixSphere.SelfAngularMatrix

/-!
# The trace, symmetric and skew moments in matched coordinates

III.2A.1, `main.tex` lines 10468–10499. Evaluate the matrix of
weighted first moments relative to the comparison map. The two
different frames remain fixed in all the entries.
-/

open MeasureTheory Metric Matrix
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- The radial moments of the trace, the symmetric part and the skew part of the first moment matrix
of the strong displacement. -/
theorem self_angular_matched {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let F := fun (z : ℝ) (η : 𝕋) => B (r z • (η : 𝔽)) + z • a
    let p := fun (z : ℝ) (η : 𝕋) (i : Fin 6) => (⟪u (F z η), f i.castSucc⟫ : ℝ)
    let M := fun z => Matrix.of (fun i j : Fin 6 =>
      (6 : ℝ) * ∫ η, (p z η i - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let t := fun z => (M z).trace / 6
    let K := fun z => M z - t z • (1 : Matrix (Fin 6) (Fin 6) ℝ)
    let S := fun z => (2 * Real.sqrt 6)⁻¹ • (K z + (K z)ᵀ)
    let N := fun z => (2 * Real.sqrt 6)⁻¹ • (K z - (K z)ᵀ)
    let m := (∑ i : Fin 6, α i.castSucc) / 6
    Integrable (fun z => r z * t z) ν ∧
      (∫ z, r z * t z ∂ν) = (∑ i : Fin 6, α i.castSucc) / 7 - 75 * Real.pi / 256 ∧
      ∀ i j, Integrable (fun z => r z * S z i j) ν ∧
        Integrable (fun z => r z * N z i j) ν ∧
        (∫ z, r z * S z i j ∂ν) =
          (if i = j then Real.sqrt 6 / 7 * (α i.castSucc - m) else 0) ∧
        (∫ z, r z * N z i j ∂ν) = 0 := by
  intro B a ν r F p M t K S N m
  obtain ⟨B', P, hB, h, hc, hp, hi, hz, -⟩ := self_angular_coordinates e
  have ht := self_angular_input hu hA B' P h hc hp hi hz
  have he : ⇑B' = B := funext hB
  rw [he] at ht
  exact self_angular_matrix_mean (M := M) (ν := ν) (r := r)
    (α := fun i : Fin 6 => α i.castSucc) (R := 75 * Real.pi / 256)
    (fun i j => (ht i j).1) (fun i j => (ht i j).2)

end HarmonicMap
