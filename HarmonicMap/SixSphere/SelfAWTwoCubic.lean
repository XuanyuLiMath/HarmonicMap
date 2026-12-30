module

public import HarmonicMap.SixSphere.SelfAWTwoAxis
public import HarmonicMap.SixSphere.SelfAxesDual
public import HarmonicMap.SixSphere.SelfModeCubicProjection

/-!
# The cubic coordinate at angular degree two

III.2C.1 and III.4C.3, (2C.1) and (AW2) in `main.tex`. The normalized
lowering of the cubic field is the quadratic harmonic of its dual
matrix. Its angular norm equals the Frobenius norm of the matrix.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace Matrix Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The matrix representing all cubic tests also represents the lowering projection. -/
theorem self_aw_two_cubic {b : 𝔽 → 𝔽} (hb : Continuous fun η : 𝕋 => b η) :
    let b₃ := fun k => harmonicProj 5 3 (fun η : 𝕋 => b η k)
    let q := ∑ k, degreeStep 5 2 k (b₃ k)
    let v := Real.sqrt 3 / 2
    let ψ := v⁻¹ • q
    ∃ Y : 𝕄, Yᵀ = Y ∧ Y.trace = 0 ∧
      (∀ T : 𝕄, Tᵀ = T → T.trace = 0 →
        let L := Matrix.toEuclideanLin T
        let H := fun w : 𝔽 => (Real.sqrt 3)⁻¹ •
          ((2 * Real.sqrt 24 * ⟪w, L w⟫) • w - (Real.sqrt 6 * ‖w‖ ^ 2) • L w)
        (∫ η : 𝕋, ⟪b η, H η⟫ ∂σ) = ∑ i, ∑ j, T i j * Y i j) ∧
      ψ = harmonicProj 5 2 (fun η : 𝕋 => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin Y η⟫) ∧
      ‖ψ‖ = ‖Y‖ := by
  intro b₃ q v ψ
  obtain ⟨Y, hs, ht, hy, -⟩ := self_axes_dual hb
  have hψ : ⇑ψ =ᵐ[σ] fun η => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin Y η⟫ :=
    (self_mode_cubic_projection hb Y hs ht hy).1
  obtain ⟨hn, he⟩ := self_aw_two_isometry Y hs ht
  have h : ψ = harmonicProj 5 2
      (fun η : 𝕋 => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin Y η⟫) :=
    Lp.ext (hψ.trans he.symm)
  exact ⟨Y, hs, ht, hy, h, (congrArg norm h).trans hn⟩

end HarmonicMap
