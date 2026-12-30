module

public import HarmonicMap.Defs.CurrentOperator
public import HarmonicMap.SixSphere.SelfAxesQuadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The cubic field for the spread of the six axes

III.2B.3 (AX5) and III.2C.1, `main.tex` lines 11154–11178 and 11245–11275.
Multiplying the trace-free quadratic by a coordinate gives degrees one and
three. Its degree-one part is one eighth of the corresponding derivative.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace Matrix

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The normalized field associated to a symmetric trace-free matrix is purely
of degree three on the angular five-sphere. -/
theorem self_axes_cubic (T : Matrix (Fin 6) (Fin 6) ℝ) (hs : Tᵀ = T) (ht : T.trace = 0) :
    let L := Matrix.toEuclideanLin T
    let H := fun w : 𝔽 => (Real.sqrt 3)⁻¹ •
      ((2 * Real.sqrt 24 * ⟪w, L w⟫) • w - (Real.sqrt 6 * ‖w‖ ^ 2) • L w)
    degreePart 5 3 H =ᵐ[σ] fun η => H η := by
  intro L H
  obtain ⟨P, hP, hΔ, he, hd⟩ := self_axes_quadratic T hs ht
  obtain ⟨φ, hφ, hq⟩ := exists_mem_of_harmonicPoly (d := 5) hP hΔ
  have hr : Real.sqrt 24 = 2 * Real.sqrt 6 := by
    rw [show (24 : ℝ) = 2 ^ 2 * 6 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hm (i : Fin 6) : harmonicProj 5 3 (fun η : 𝕋 => H η i) =ᵐ[σ] fun η => H η i := by
    let a : 𝔽 := EuclideanSpace.single i 1
    let c := (Real.sqrt 3)⁻¹ * (2 * Real.sqrt 24)
    let ψ := dirStep 5 3 a φ
    have hψ : c • ψ ∈ sphericalHarmonic 5 3 :=
      Submodule.smul_mem _ _ (dirStep_mem 3 a φ)
    have hψ' : ⇑(c • ψ) =ᵐ[σ] fun η => H η i := by
      have h₁ := degreeStep_ae_eq_pderiv (d := 5) (l := 1) i hP hΔ hq
      have h₂ : ψ = sphereMul 5 a φ - degreeStep 5 1 i φ :=
        eq_sub_of_add_eq (sphereMul_eq_dirStep_add (l := 1) a hφ).1.symm
      filter_upwards [Lp.coeFn_smul c ψ, h₁, hq, coeFn_sphereMul 5 a φ,
        Lp.coeFn_sub (sphereMul 5 a φ) (degreeStep 5 1 i φ)] with η h₃ h₄ h₅ h₆ h₇
      rw [hd, show (2 : ℝ) * (↑(1 : ℕ)) + ↑(5 : ℕ) + 1 = 8 by norm_num] at h₄
      have h₈ : degreeStep 5 1 i φ η = L η i / 4 := by
        unfold L
        linarith only [h₄]
      rw [h₃, Pi.smul_apply, h₂, h₇, Pi.sub_apply, h₆, h₅, he, h₈]
      simp only [H, L, c, a, EuclideanSpace.inner_single_right, conj_trivial, one_mul,
        PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, mem_sphere_zero_iff_norm.mp η.2, hr]
      ring
    rw [harmonicProj_of_ae_eq hψ'.symm, Submodule.starProjection_eq_self_iff.mpr hψ]
    exact hψ'
  filter_upwards [ae_all_iff.mpr hm] with η hη
  ext i
  exact hη i

end HarmonicMap
