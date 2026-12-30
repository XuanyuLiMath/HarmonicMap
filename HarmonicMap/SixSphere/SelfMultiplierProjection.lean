module

public import HarmonicMap.SixSphere.SelfAxesQuadratic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear projection of the quadratic multiplier times a coordinate

III.2C.2, (2C.3), `main.tex` lines 11306–11310. In six ambient
dimensions the lowering step from degree two is one eighth of
the directional derivative of the homogeneous quadratic.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace Matrix

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The trace-free quadratic is its degree-two projection. Multiplication by
an arbitrary linear coordinate has linear part given by one quarter of T. -/
theorem self_multiplier_projection (T : Matrix (Fin 6) (Fin 6) ℝ) (hs : Tᵀ = T)
    (ht : T.trace = 0) :
    let L := Matrix.toEuclideanLin T
    let θ := fun w : 𝔽 => (⟪w, L w⟫ : ℝ)
    let φ := harmonicProj 5 2 (fun η : 𝕋 => θ η)
    (⇑φ =ᵐ[σ] fun η => θ η) ∧
      ∀ a : 𝔽, ⇑(dirStep 5 1 a φ) =ᵐ[σ] fun η => (⟪a, L (η : 𝔽)⟫ : ℝ) / 4 := by
  intro L θ φ
  obtain ⟨P, hP, hΔ, he, hd⟩ := self_axes_quadratic T hs ht
  obtain ⟨ψ, hψ, hq⟩ := exists_mem_of_harmonicPoly (d := 5) hP hΔ
  have hθ : ⇑ψ =ᵐ[σ] fun η => θ η :=
    hq.trans (Filter.Eventually.of_forall fun η => he η)
  have hφ : φ = ψ := by
    unfold φ
    rw [harmonicProj_of_ae_eq hθ.symm, Submodule.starProjection_eq_self_iff.mpr hψ]
  rw [hφ]
  refine ⟨hθ, fun a => ?_⟩
  have hc (i : Fin 6) : ⇑(degreeStep 5 1 i ψ) =ᵐ[σ] fun η => L η i / 4 := by
    filter_upwards [degreeStep_ae_eq_pderiv (d := 5) (l := 1) i hP hΔ hq] with η h
    rw [hd, show (2 : ℝ) * (↑(1 : ℕ)) + ↑(5 : ℕ) + 1 = 8 by norm_num] at h
    unfold L
    linarith only [h]
  rw [dirStep_eq_sum (EuclideanSpace.basisFun (Fin 6) ℝ)]
  simp only [EuclideanSpace.basisFun_apply, dirStep_single, EuclideanSpace.inner_single_left,
    conj_trivial, one_mul]
  filter_upwards [Lp.coeFn_fun_finsetSum univ (fun i => a i • degreeStep 5 1 i ψ),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (a i) (degreeStep 5 1 i ψ)),
    ae_all_iff.mpr hc] with η hsum hsmul hη
  rw [hsum, PiLp.inner_apply, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [hsmul i, Pi.smul_apply, smul_eq_mul, hη i, RCLike.inner_apply, conj_trivial]
  ring

end HarmonicMap
