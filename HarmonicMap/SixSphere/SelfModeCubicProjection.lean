module

public import HarmonicMap.SixSphere.SelfModeCubicPair
import HarmonicMap.SixSphere.SelfModeMatrix
import HarmonicMap.SixSphere.SelfModeTensor
import HarmonicMap.Sphere.DirStep

/-!
# The cubic matrix of a continuous angular field

III.2C.1, `main.tex` lines 11249–11275. The dual characterization of
Y₃ in the second projection determines the entire lower component at
degree three, including the case of a vanishing matrix.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace Matrix Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The dual coordinate in `self_mode_second` represents the actual lowering projection. -/
theorem self_mode_cubic_projection {b : 𝔽 → 𝔽} (hb : Continuous fun η : 𝕋 => b η)
    (Y : 𝕄) (hs : Yᵀ = Y) (ht : Y.trace = 0)
    (hy : ∀ T : 𝕄, Tᵀ = T → T.trace = 0 →
        let L := Matrix.toEuclideanLin T
        let H := fun w : 𝔽 => (Real.sqrt 3)⁻¹ •
          ((2 * Real.sqrt 24 * ⟪w, L w⟫) • w - (Real.sqrt 6 * ‖w‖ ^ 2) • L w)
        (∫ η : 𝕋, ⟪b η, H η⟫ ∂σ) = ∑ i, ∑ j, T i j * Y i j) :
    let L := Matrix.toEuclideanLin Y
    let H := fun w : 𝔽 => (Real.sqrt 3)⁻¹ •
      ((2 * Real.sqrt 24 * ⟪w, L w⟫) • w - (Real.sqrt 6 * ‖w‖ ^ 2) • L w)
    let b₃ := fun k => harmonicProj 5 3 (fun η : 𝕋 => b η k)
    let q := ∑ k, degreeStep 5 2 k (b₃ k)
    let v := Real.sqrt 3 / 2
    let ψ := v⁻¹ • q
    (⇑ψ =ᵐ[σ] fun η => Real.sqrt 24 * ⟪(η : 𝔽), L η⟫) ∧
      ∀ k, ⇑(v⁻¹ • degreeStep 5 3 k ψ) =ᵐ[σ] fun η => H η k := by
  intro L H b₃ q v ψ
  have hp : ψ ∈ sphericalHarmonic 5 2 :=
    Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ => degreeStep_mem 2 k (b₃ k))
  obtain ⟨D, hd, hd', he⟩ := self_mode_tensor hp
  obtain ⟨y, hy₁, hy₂, hn⟩ := self_mode_matrix Y hs ht
  have hD : ‖ψ‖ ^ 2 = ‖D‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ he he]
    simp_rw [← sq]
    exact (self_axes_isometry D hd hd').1
  have h := self_mode_matrix_compare D Y ψ y hD hn
    ((self_mode_cubic_pair hb D hd hd' hp he).trans (hy D hd hd'))
    ((self_mode_cubic_pair hb Y hs ht hy₁ hy₂).trans (hy Y hs ht))
  rw [h]
  exact ⟨hy₂, self_mode_cubic_step Y hs ht hy₂⟩

end HarmonicMap
