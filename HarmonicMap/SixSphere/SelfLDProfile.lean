module

public import HarmonicMap.SixSphere.SelfAKFrame
public import HarmonicMap.SixSphere.SelfAKLinkMatrix
import HarmonicMap.SixSphere.SelfAKCenterDerivative
import HarmonicMap.SixSphere.SelfAngularFrame

/-!
# The centered symmetric profile in the derivative pairing

III.6A.5 of `main.tex`, (6A.3). The derivative of the even first
moment uses the odd part of the conformal derivative matrix.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The centered symmetric coefficient and its weighted meridional derivative. -/
theorem self_ld_profile {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (S₀ : 𝕄) :
    let B := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let F := fun (z : ℝ) (η : 𝕋) => B (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let M := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (F z η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let D := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      ⟪conformalField u a (F z η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
    let O := fun z => (1 / 2 : ℝ) • (M z + M (-z))
    let E := fun z => (1 / 2 : ℝ) • (D z - D (-z))
    let S := fun t => selfAKSym (O t) - S₀
    let R := fun t => selfAKSym (E t)
    ContinuousOn S (Icc (-1) 1) ∧ ContinuousOn R (Icc (-1) 1) ∧
      ∀ t ∈ Ioo (-1) 1, HasDerivAt S ((1 - t ^ 2)⁻¹ • R t) t := by
  intro B a F M D O E S R
  obtain ⟨B', hB, hb, -⟩ := self_angular_frame e
  have hm := self_ak_link_matrix hu B' a hb (e.norm_eq_one _) (fun i => f i.castSucc)
  rw [show ⇑B' = B from funext hB] at hm
  obtain ⟨cM, cD, hd⟩ := hm
  obtain ⟨cO, cE, he, hO⟩ := self_ak_even_meridian cM cD hd
  obtain ⟨A, _, _, hA, -⟩ := self_ak_frame_maps
  have h := self_ak_center_derivative A S₀ cO cE he hO
  unfold S R
  rw [← hA]
  exact ⟨h.1, h.2.1, h.2.2.2⟩

end HarmonicMap
