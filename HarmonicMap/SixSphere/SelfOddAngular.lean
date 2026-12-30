module

public import HarmonicMap.SixSphere.SelfAxesQuadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The strong angular cubic

III.3A.3 and III.3B.1, `main.tex` lines 12008–12068 and 12311–12345.
Multiplying the centered diagonal quadratic by an angular coordinate
gives degrees one and three. Its linear part is one eighth of the
corresponding derivative, hence one fourth of the diagonal coefficient
times that coordinate.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace Matrix

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "μ" => sphereMeasure 𝔽

/-- The centered cubic in (RE13) belongs to angular degree three on the five-sphere. -/
theorem self_odd_angular (w : Fin 6 → ℝ) (hw : ∑ i, w i = 0) (i : Fin 6) :
    ∃ F : Lp ℝ 2 μ, F ∈ sphericalHarmonic 5 3 ∧
      ⇑F =ᵐ[μ] fun ξ => (ξ : 𝔽) i * ∑ j, (w j - w i / 4) * (ξ : 𝔽) j ^ 2 := by
  let T := Matrix.diagonal w
  have ht : T.trace = 0 := by simpa [T, Matrix.trace] using hw
  have hT (ξ : 𝔽) (j) : Matrix.toEuclideanLin T ξ j = w j * ξ j :=
    Matrix.mulVec_diagonal w (fun k => ξ k) j
  have hq (ξ : 𝔽) : ⟪ξ, Matrix.toEuclideanLin T ξ⟫ = ∑ j, w j * ξ j ^ 2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hT]
    exact sum_congr rfl fun j _ => by ring
  obtain ⟨P, hP, hΔ, he, hd⟩ := self_axes_quadratic T (by simp [T]) ht
  obtain ⟨φ, hφ, hφe⟩ := exists_mem_of_harmonicPoly (d := 5) hP hΔ
  let a : 𝔽 := EuclideanSpace.single i 1
  have hs : dirStep 5 3 a φ = sphereMul 5 a φ - degreeStep 5 1 i φ :=
    eq_sub_of_add_eq (sphereMul_eq_dirStep_add (l := 1) a hφ).1.symm
  refine ⟨dirStep 5 3 a φ, dirStep_mem 3 a φ, ?_⟩
  rw [hs]
  have h₁ := degreeStep_ae_eq_pderiv (d := 5) (l := 1) i hP hΔ hφe
  filter_upwards [Lp.coeFn_sub (sphereMul 5 a φ) (degreeStep 5 1 i φ),
    coeFn_sphereMul 5 a φ, hφe, h₁] with ξ hsub hmul hval hder
  have hlin : degreeStep 5 1 i φ ξ = w i * (ξ : 𝔽) i / 4 := by
    rw [hd, hT, show (2 : ℝ) * (↑(1 : ℕ)) + ↑(5 : ℕ) + 1 = 8 by norm_num] at hder
    linarith only [hder]
  have hnorm : ∑ j, (ξ : 𝔽) j ^ 2 = 1 := by
    simpa [mem_sphere_zero_iff_norm.mp ξ.2] using (EuclideanSpace.norm_sq_eq (ξ : 𝔽)).symm
  rw [hsub, Pi.sub_apply, hmul, hval, he, hq, hlin]
  simp only [a, EuclideanSpace.inner_single_right, conj_trivial, one_mul,
    sub_mul, sum_sub_distrib, ← mul_sum, hnorm]
  ring

end HarmonicMap
