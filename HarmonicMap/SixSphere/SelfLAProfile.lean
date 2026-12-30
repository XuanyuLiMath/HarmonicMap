module

public import HarmonicMap.SixSphere.SelfHDMatrix
import HarmonicMap.SixSphere.SelfAngularLinear
import HarmonicMap.SixSphere.SelfHDContinuous
import HarmonicMap.SixSphere.SelfHDMeanData
import HarmonicMap.SixSphere.SelfHDZero
import Mathlib.Tactic.Ring

/-!
# The constant and linear profiles in the interaction with the average

III.6A.4 of `main.tex`, (EC6). Identify the two projections and their
weighted derivatives in the coordinates of the mean and moment matrix.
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

private theorem la_zero {g : 𝔽 → 𝔽} (hg : Continuous fun η : 𝕋 => g η)
    {v : 𝔽} (hv : (∫ η : 𝕋, g η ∂σ) = v) (k : Fin 6) :
    ⇑(harmonicProj 5 0 (fun η : 𝕋 => g η k)) =ᵐ[σ] fun _ => v k := by
  filter_upwards [(self_hd_zero hg).2.2] with η hη
  exact congrArg (fun w : 𝔽 => w k) (hη.trans hv)

private theorem la_one {g : 𝔽 → 𝔽} (hg : Continuous fun η : 𝕋 => g η)
    {M : 𝕄} (hm : selfHDMatrix g = M) (k : Fin 6) :
    ⇑(harmonicProj 5 1 (fun η : 𝕋 => g η k)) =ᵐ[σ] fun η =>
      Matrix.toEuclideanLin M (η : 𝔽) k := by
  rw [← hm]
  filter_upwards [(self_angular_linear hg).1] with η hη
  exact congrArg (fun w : 𝔽 => w k) hη

/-- The degree-zero and degree-one coordinates in (EC6) at every height.
The linear fields use the raw moment matrices, before division by √6. -/
theorem self_la_profile {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let ι := fun y : 𝔽 => ∑ i : Fin 6, (y i : ℝ) • e i.castSucc
    let a := e (Fin.last 6)
    let r := fun z : ℝ => Real.sqrt (1 - z ^ 2)
    let Z := fun z (w : 𝔽) => ι (r z • w) + z • a
    let J := fun w : 𝔼 => WithLp.toLp 2 (fun i : Fin 6 => (⟪w, f i.castSucc⟫ : ℝ))
    let q := fun z w => J (u (Z z w)) - w
    let d := fun z w => J (conformalField u a (Z z w))
    let G := fun z w => (1 / 2 : ℝ) • (q z w + (1 : ℝ) • q (-z) w)
    let D := fun z w => (1 / 2 : ℝ) • (d z w - (1 : ℝ) • d (-z) w)
    let M₁ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (Z z η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let D₁₁ := fun z => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      ⟪conformalField u a (Z z η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
    let O := fun z => (1 / 2 : ℝ) • (M₁ z + M₁ (-z))
    let E₁ := fun z => (1 / 2 : ℝ) • (D₁₁ z - D₁₁ (-z))
    let V := fun t => WithLp.toLp 2 (fun i : Fin 6 => ∫ η : 𝕋, (⟪u (Z t η), f i.castSucc⟫ : ℝ) ∂σ)
    let N := fun t (i : Fin 6) => ∫ η : 𝕋, (⟪conformalField u a (Z t η), f i.castSucc⟫ : ℝ) ∂σ
    let F := fun t => WithLp.toLp 2 (fun i => (V t i + V (-t) i) / 2)
    let X := fun t => WithLp.toLp 2 (fun i => (N t i - N (-t) i) / 2)
    let x := fun i z k => harmonicProj 5 i (fun η : 𝕋 => G z η k)
    let y := fun i z k => harmonicProj 5 i (fun η : 𝕋 => D z η k)
    ∀ t ∈ Icc (-1 : ℝ) 1,
      (∀ k, ⇑(x 0 t k) =ᵐ[σ] fun _ => F t k) ∧
      (∀ k, ⇑(y 0 t k) =ᵐ[σ] fun _ => X t k) ∧
      (∀ k, ⇑(x 1 t k) =ᵐ[σ] fun η => Matrix.toEuclideanLin (O t) (η : 𝔽) k) ∧
      (∀ k, ⇑(y 1 t k) =ᵐ[σ] fun η => Matrix.toEuclideanLin (E₁ t) (η : 𝔽) k) := by
  intro ι a r Z J q d G D M₁ D₁₁ O E₁ V N F X x y t ht
  obtain ⟨hg, cd⟩ := self_hd_continuous hu e f 1 t ht
  have cg : Continuous fun η : 𝕋 => G t η := continuous_sphere_restrict hg.continuousOn
  have hm : selfHDMatrix (G t) = (1 / 2 : ℝ) • (M₁ t + (1 : ℝ) • M₁ (-t)) ∧
      selfHDMatrix (D t) = (1 / 2 : ℝ) • (D₁₁ t - (1 : ℝ) • D₁₁ (-t)) :=
    self_hd_matrix hu e f 1 t ht
  rw [one_smul, one_smul] at hm
  obtain ⟨h₁, h₂, -⟩ := (self_hd_mean_data hu e f 1 0).2.2 t ht
  refine ⟨la_zero cg (v := F t) ?_, la_zero (g := D t) cd (v := X t) ?_,
    la_one cg hm.1, la_one (g := D t) cd hm.2⟩
  · refine h₁.trans ?_
    rw [one_smul]
    ext i
    change 1 / 2 * (V t i + V (-t) i) = (V t i + V (-t) i) / 2
    ring
  · refine h₂.trans ?_
    rw [one_smul]
    ext i
    change 1 / 2 * (N t i - N (-t) i) = (N t i - N (-t) i) / 2
    ring

end HarmonicMap
