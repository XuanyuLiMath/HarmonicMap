module

public import HarmonicMap.SixSphere.SelfAngularLinear
public import HarmonicMap.SixSphere.SelfAdjacentContinuous
import HarmonicMap.SixSphere.SelfStrongBasis
import HarmonicMap.SixSphere.SelfAWMean
import Mathlib.Tactic.Ring

/-!
# Linear angular projection of the radially odd displacement

III.5E.2 of `main.tex`. The matrix of angular first moments is linear.
Reflection takes the difference of the displacement matrices and the
sum of the weighted derivative matrices.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

private theorem oc_five_linear_mix (x y : 𝔽 → 𝔽) (c : ℝ)
    (hx : Continuous fun η : 𝕋 => x η) (hy : Continuous fun η : 𝕋 => y η) :
    let M := fun b : 𝔽 → 𝔽 => Matrix.of (fun i j : Fin 6 =>
      6 * ∫ η : 𝕋, b η i * (η : 𝔽) j ∂σ)
    let b := fun w => (1 / 2 : ℝ) • (x w + c • y w)
    ∀ k, ⇑(harmonicProj 5 1 (fun η : 𝕋 => b η k)) =ᵐ[σ]
      fun η => Matrix.toEuclideanLin ((1 / 2 : ℝ) • (M x + c • M y)) (η : 𝔽) k := by
  intro M b
  have hb : Continuous fun η : 𝕋 => b η :=
    (continuous_const (y := (1 / 2 : ℝ))).smul (hx.add ((continuous_const (y := c)).smul hy))
  have hm : M b = (1 / 2 : ℝ) • (M x + c • M y) := by
    ext i j
    have hi (w : 𝔽 → 𝔽) (hw : Continuous fun η : 𝕋 => w η) :
        Integrable (fun η : 𝕋 => w η i * (η : 𝔽) j) σ :=
      integrable_sphere_of_continuous 5 _ (((EuclideanSpace.proj i : 𝔽 →L[ℝ] ℝ).continuous.comp
        hw).mul ((EuclideanSpace.proj j : 𝔽 →L[ℝ] ℝ).continuous.comp continuous_subtype_val))
    have h (η : 𝕋) : b η i * (η : 𝔽) j =
        1 / 2 * (x η i * (η : 𝔽) j + c * (y η i * (η : 𝔽) j)) := by
      change 1 / 2 * (x η i + c * y η i) * (η : 𝔽) j = _
      ring
    simp only [M, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, h]
    rw [integral_const_mul, integral_add (hi x hx) ((hi y hy).const_mul c), integral_const_mul]
    ring
  have hp : degreePart 5 1 b =ᵐ[σ] fun η => Matrix.toEuclideanLin (M b) (η : 𝔽) :=
    (self_angular_linear (b := b) hb).1
  rw [hm] at hp
  intro k
  filter_upwards [hp] with η hη
  exact congrArg (fun v : 𝔽 => v k) hη

/-- The two angular degree-one projections in (OC5) have the raw moment matrices O and E. -/
theorem self_oc_five_linear {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let ι := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => ι (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪u (Z t w), f k.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪conformalField u a (Z t w), f k.castSucc⟫ : ℝ))
    let F := fun t w => (1 / 2 : ℝ) • (q t w + (-1 : ℝ) • q (-t) w)
    let G := fun t w => (1 / 2 : ℝ) • (d t w - (-1 : ℝ) • d (-t) w)
    let A := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (Z t η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let D := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      ⟪conformalField u a (Z t η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
    let O := fun t => (1 / 2 : ℝ) • (A t - A (-t))
    let E := fun t => (1 / 2 : ℝ) • (D t + D (-t))
    ∀ t ∈ Icc (-1 : ℝ) 1,
      (∀ k, ⇑(harmonicProj 5 1 (fun η : 𝕋 => F t η k)) =ᵐ[σ]
        fun η => Matrix.toEuclideanLin (O t) (η : 𝔽) k) ∧
      (∀ k, ⇑(harmonicProj 5 1 (fun η : 𝕋 => G t η k)) =ᵐ[σ]
        fun η => Matrix.toEuclideanLin (E t) (η : 𝔽) k) := by
  intro ι a r Z q d F G A D O E t ht
  obtain ⟨B, hB, h, -⟩ := self_angular_frame e
  obtain ⟨cu, cd, -⟩ := self_adjacent_continuous hu B a h (e.norm_eq_one _)
  rw [show ⇑B = ι from funext hB] at cu cd
  let P := fun v : 𝔼 => WithLp.toLp 2 (fun k : Fin 6 => (⟪v, f k.castSucc⟫ : ℝ))
  obtain ⟨C, -, -, hC⟩ := self_strong_basis f
  have cp : Continuous P := by
    rw [← show ⇑C.toContinuousLinearMap.adjoint = P from hC]
    exact C.toContinuousLinearMap.adjoint.continuous
  have hq (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) : Continuous fun η : 𝕋 => q z η :=
    (cp.comp (self_aw_slice (g := fun t η => u (Z t η)) cu hz)).sub continuous_subtype_val
  have hd (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) : Continuous fun η : 𝕋 => d z η :=
    cp.comp (self_aw_slice (g := fun t η => conformalField u a (Z t η)) cd hz)
  have hn : -t ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  constructor
  · have hp := oc_five_linear_mix (q t) (q (-t)) (-1) (hq t ht) (hq (-t) hn)
    simp only [F, O, neg_one_smul, ← sub_eq_add_neg] at hp ⊢
    exact hp
  · have hp := oc_five_linear_mix (d t) (d (-t)) 1 (hd t ht) (hd (-t) hn)
    simp only [G, E, neg_one_smul, sub_neg_eq_add, one_smul] at hp ⊢
    exact hp

end HarmonicMap
