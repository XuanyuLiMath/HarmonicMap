module

public import HarmonicMap.Defs.SelfHD
public import HarmonicMap.Defs.ConformalField
public import HarmonicMap.SixSphere.SelfAKFrame
import HarmonicMap.SixSphere.SelfAngularLinear
import HarmonicMap.SixSphere.SelfAngularFrame
import HarmonicMap.SixSphere.SelfAdjacentContinuous
import HarmonicMap.SixSphere.SelfAWMean
import Mathlib.Tactic.Ring

/-!
# First angular matrix of each reflected field

III.5A.1–2 of `main.tex`. The matrix of first moments commutes with
linear combinations. The reflected derivative takes the opposite sign
at the second height.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The degree-one projection in the normalized matrix coordinates of (5A.1). -/
theorem self_hd_matrix_linear {g : 𝔽 → 𝔽} (hg : Continuous fun η : 𝕋 => g η) :
    let M := selfHDMatrix g
    ∀ᵐ η ∂σ, degreePart 5 1 g η =
      selfAKLinear (selfAKSym M + selfAKSkew M - (selfAKTrace M / Real.sqrt 6) • (1 : 𝕄)) η := by
  intro M
  have h : degreePart 5 1 g =ᵐ[σ] fun η => Matrix.toEuclideanLin M (η : 𝔽) :=
    (self_angular_linear hg).1
  obtain ⟨-, -, -, he, -⟩ := self_ak_frame M
  filter_upwards [h] with η hη
  conv_lhs => rw [hη, he, map_smul, LinearMap.smul_apply]
  rfl

private theorem hd_matrix_mix {x y : 𝔽 → 𝔽} (c : ℝ)
    (hx : ∀ i, Continuous fun η : 𝕋 => x η i) (hy : ∀ i, Continuous fun η : 𝕋 => y η i) :
    selfHDMatrix (fun w => (1 / 2 : ℝ) • (x w + c • y w)) =
      (1 / 2 : ℝ) • (selfHDMatrix x + c • selfHDMatrix y) := by
  ext i j
  have hi {g : 𝔽 → 𝔽} (hg : Continuous fun η : 𝕋 => g η i) :
      Integrable (fun η : 𝕋 => g η i * (η : 𝔽) j) σ :=
    integrable_sphere_of_continuous 5 _ (hg.mul
      ((EuclideanSpace.proj j : 𝔽 →L[ℝ] ℝ).continuous.comp continuous_subtype_val))
  have h (η : 𝕋) : (1 / 2 : ℝ) * (x η i + c * y η i) * (η : 𝔽) j =
      1 / 2 * (x η i * (η : 𝔽) j + c * (y η i * (η : 𝔽) j)) := by ring
  simp only [selfHDMatrix, Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply,
    PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, h]
  rw [integral_const_mul, integral_add (hi (g := x) (hx i)) ((hi (g := y) (hy i)).const_mul c),
    integral_const_mul]
  ring

/-- The first angular matrices of the displacement and its weighted derivative. -/
theorem self_hd_matrix {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (c : ℝ) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪u (Z t w), f i.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun i : Fin 6 =>
      (⟪conformalField u a (Z t w), f i.castSucc⟫ : ℝ))
    let F := fun t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
    let D := fun t w => (1 / 2 : ℝ) • (d t w - c • d (-t) w)
    let A₀ := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (Z t η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let D₀ := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      ⟪conformalField u a (Z t η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
    ∀ t ∈ Icc (-1 : ℝ) 1,
      selfHDMatrix (F t) = (1 / 2 : ℝ) • (A₀ t + c • A₀ (-t)) ∧
      selfHDMatrix (D t) = (1 / 2 : ℝ) • (D₀ t - c • D₀ (-t)) := by
  intro B a r Z q d F D A₀ D₀ t ht
  obtain ⟨B', hB, h, -⟩ := self_angular_frame e
  obtain ⟨cu, cd, -⟩ := self_adjacent_continuous hu B' a h (e.norm_eq_one _)
  rw [show ⇑B' = B from funext hB] at cu cd
  have cq (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) (i : Fin 6) :
      Continuous fun η : 𝕋 => q z η i := by
    have h : Continuous fun η : 𝕋 => u (Z z η) :=
      self_aw_slice (g := fun t η => u (Z t η)) cu hz
    exact (h.inner (𝕜 := ℝ) (continuous_const (y := f i.castSucc))).sub
      ((EuclideanSpace.proj i : 𝔽 →L[ℝ] ℝ).continuous.comp continuous_subtype_val)
  have hd (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) (i : Fin 6) :
      Continuous fun η : 𝕋 => d z η i := by
    have h : Continuous fun η : 𝕋 => conformalField u a (Z z η) :=
      self_aw_slice (g := fun t η => conformalField u a (Z t η)) cd hz
    exact h.inner (𝕜 := ℝ) (continuous_const (y := f i.castSucc))
  have hn : -t ∈ Icc (-1 : ℝ) 1 := ⟨neg_le_neg ht.2, neg_le.mp ht.1⟩
  refine ⟨hd_matrix_mix (x := q t) (y := q (-t)) c (cq t ht) (cq _ hn), ?_⟩
  have hD := hd_matrix_mix (x := d t) (y := d (-t)) (-c) (hd t ht) (hd _ hn)
  simp only [neg_smul, ← sub_eq_add_neg] at hD
  exact hD

end HarmonicMap
