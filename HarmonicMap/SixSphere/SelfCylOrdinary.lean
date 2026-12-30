module

public import HarmonicMap.SixSphere.SelfCylSliceSeries
public import HarmonicMap.SixSphere.SelfCylColumns
import HarmonicMap.SixSphere.SelfAngularFrame
import HarmonicMap.SixSphere.SelfAngularLaw
import HarmonicMap.SixSphere.SelfAngularPoles
import HarmonicMap.Link.Hessian
import HarmonicMap.Sphere.Parseval
import HarmonicMap.Sphere.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Equality for each projected Dirichlet energy

III.2A.1 and III.4F.1 of `main.tex`. Recover equality in the upper bound of III.4E.3
by summing all the modes on each interior slice.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝓗" => Lp ℝ 2 σ

/-- The Dirichlet series in every angular component has the exact value needed in (WH4). -/
theorem self_cyl_ordinary {y : 𝔼 → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (p : ℕ → ℕ → 𝓛) :
    let I := fun w : 𝔽 => ∑ k : Fin 6, (w k : ℝ) • e k.castSucc
    let a := e (Fin.last 6)
    let F := fun (z : ℝ) (η : 𝕋) => I (Real.sqrt (1 - z ^ 2) • (η : 𝔽)) + z • a
    let V := fun i z => harmonicProj 5 i (fun η => y (F z η))
    let D := fun i z => harmonicProj 5 i (fun η => fderiv ℝ (homExt y) (F z η) a)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let P := fun j => harmonicProj 6 j (fun ξ : 𝕊 => y ξ)
    let A := fun i t => (‖D i t‖ ^ 2 + sphericalEigenvalue 5 i * ‖V i t‖ ^ 2) / (1 - t ^ 2)
    (∀ j i, j < i → p j i = 0) →
    (∀ j, (∑ i ∈ Finset.range (j + 1), ‖p j i‖ ^ 2) = ‖P j‖ ^ 2) →
    (∀ i, Integrable (A i) ν) →
    (∀ i, (∫ t, A i t ∂ν) ≤ ∑' j, sphericalEigenvalue 6 j * ‖p j i‖ ^ 2) →
    ∀ i, HasSum (fun j => sphericalEigenvalue 6 j * ‖p j i‖ ^ 2) (∫ t, A i t ∂ν) := by
  intro I a F V D ν P A hz hr hi hle
  obtain ⟨B, hB, hb, hb'⟩ := self_angular_frame e
  have ha : ‖a‖ = 1 := e.norm_eq_one _
  have hg := integrable_sphere_of_continuousOn 6 _ (continuousOn_gradNormSq hy)
  obtain ⟨hI, hF⟩ := self_angular_fubini B a hb ha _ hb' (gradNormSq (homExt y)) hg
  have hBI : ⇑B = I := funext hB
  let g := fun t => ∫ η : 𝕋, gradNormSq (homExt y) (F t η) ∂σ
  have ig : Integrable g ν := by
    have ix := hI.integral_prod_left
    simp only [hBI] at ix
    exact ix
  have he : (∀ᵐ t ∂ν, HasSum (fun i => A i t) (g t)) := by
    filter_upwards [(self_angular_poles a ha).1] with t ht
    have h := self_cyl_slice_series hy e B hB hb t ht
    simp only [hBI] at h
    exact h
  have hn (m : ℕ) (j : ℕ) (hm : 1 ≤ m) : 0 ≤ sphericalEigenvalue m j := by
    unfold sphericalEigenvalue
    refine mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ?_)
    exact le_trans (by exact_mod_cast hm : (1 : ℝ) ≤ m) (le_add_of_nonneg_left (Nat.cast_nonneg j))
  have hs : HasSum (fun i => ∫ t, A i t ∂ν) (∫ t, g t ∂ν) := by
    refine hasSum_integral_of_dominated_convergence A (fun i => (hi i).aestronglyMeasurable)
      (fun i => ?_) (he.mono fun _ ht => ht.summable) (ig.congr ?_) he
    · filter_upwards [(self_angular_poles a ha).1] with t ht
      have hp : 0 ≤ A i t := div_nonneg
        (add_nonneg (sq_nonneg _) (mul_nonneg (hn 5 i (by decide)) (sq_nonneg _))) ht.le
      exact le_of_eq ((Real.norm_eq_abs _).trans (abs_of_nonneg hp))
    exact he.mono fun _ ht => ht.tsum_eq.symm
  have hP : HasSum (fun j => sphericalEigenvalue 6 j * ‖P j‖ ^ 2) (∫ t, g t ∂ν) := by
    have h := sphere_dirichlet_parseval 6 y hy
    rw [hF] at h
    simp only [hBI, harmonicComponentSq_eq_normSq] at h
    exact h
  refine self_cyl_columns (C := fun j i => sphericalEigenvalue 6 j * ‖p j i‖ ^ 2)
    hs hP (fun j i => mul_nonneg (hn 6 j (by decide)) (sq_nonneg _)) ?_ ?_ hle
  · intro j i h
    simp [hz j i h]
  intro j
  rw [← Finset.mul_sum, hr]

end HarmonicMap
