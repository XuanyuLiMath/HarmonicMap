module

public import HarmonicMap.SixSphere.SelfAKLinkMatrix
public import HarmonicMap.SixSphere.SelfAKApply

/-!
# The odd radial estimate for a smooth link

III.5A.2 of `main.tex`. The angular coordinates come from the smooth link and its
conformal field. Both endpoint regularity and the derivative formula follow
from the meridian projection.
-/

open MeasureTheory Metric Set Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽

/-- The radially odd first-mode comparison with the actual first angular moments. -/
theorem self_ak_link {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (B : 𝔽 →ₗᵢ[ℝ] 𝔼) (a : 𝔼) (h : ∀ w, ⟪B w, a⟫ = (0 : ℝ)) (ha : ‖a‖ = 1)
    (f : Fin 6 → 𝔼) (v : Fin 6 → ℝ) (hv : (diagonal v).trace = 0)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hk : ‖diagonal v‖ ≤ 7.114 * p) :
    let F := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let M := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (F z η), f i⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let D := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      ⟪conformalField u a (F z η), f i⟫ * (η : 𝔽) j ∂σ)
    let O := fun z => (1 / 2 : ℝ) • (M z - M (-z))
    let E := fun z => (1 / 2 : ℝ) • (D z + D (-z))
    let S := fun z => selfAKSym (O z)
    let N := fun z => selfAKSkew (O z)
    let h := fun z => selfAKTrace (O z)
    let DS := fun z => selfAKSym (E z)
    let DN := fun z => selfAKSkew (E z)
    let H := fun z => selfAKTrace (E z)
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let B := fun z : ℝ => selfWRBc + 1.14 * (1 - z ^ 2)
    let F := fun z => B z * ‖DS z‖ ^ 2 + B z * ‖DN z‖ ^ 2 + B z * H z ^ 2 +
      selfAKOddRaw (diagonal v) (S z) (N z) (h z) z
    let G := fun z => B z * ‖DS z - selfAKShift z • S z‖ ^ 2 +
      B z * ‖DN z - selfAKShift z • N z‖ ^ 2 + B z * H z ^ 2 +
      selfAKOddBound p (S z) (N z) (h z) z
    Integrable G ρ ∧ Integrable F ρ ∧ (∫ z, G z ∂ρ) ≤ ∫ z, F z ∂ρ := by
  obtain ⟨cM, cD, hd⟩ := self_ak_link_matrix hu B a h ha f
  exact self_ak_apply a ha v hv cM cD hd hp hp' hk

end HarmonicMap
