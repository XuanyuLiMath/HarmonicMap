module

public import HarmonicMap.SixSphere.SelfCylEnergy
public import HarmonicMap.Sphere.CurrentOperator
import HarmonicMap.Analysis.L2Parseval
import HarmonicMap.Link.Hessian
import HarmonicMap.Sphere.Measure
import HarmonicMap.Sphere.Parseval
import Mathlib.Tactic.NormNum

/-!
# Energy of one angular mode on an interior slice

III.2A.1–2 and III.4E.3, `main.tex` lines 10425–10444, 10548–10561 and
15336–15350. Project the axial derivative and retain one nonnegative
term of the angular Dirichlet series.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓗" => Lp ℝ 2 σ

private theorem cyl_slice_angular {g : 𝔽 → ℝ} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ)
    {Y : 𝓗} (hY : ⇑Y =ᵐ[σ] fun η : 𝕋 => g η) (i : ℕ) :
    sphericalEigenvalue 5 i * ‖(sphericalHarmonic 5 i).starProjection Y‖ ^ 2 ≤
      ∫ η : 𝕋, gradNormSq (homExt g) η ∂σ := by
  have hp := sphere_dirichlet_parseval 5 g hg
  rw [← harmonicProj_of_ae_eq hY.symm, ← harmonicComponentSq_eq_normSq]
  refine (hp.summable.le_tsum i fun n _ => ?_).trans_eq hp.tsum_eq
  refine mul_nonneg ?_ (harmonicComponentSq_nonneg 5 n g)
  unfold sphericalEigenvalue
  refine mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ?_)
  exact le_trans (by norm_num) (le_add_of_nonneg_left (Nat.cast_nonneg n))

/-- One angular mode of the ordinary energy is bounded by the full slice energy. -/
theorem self_cyl_slice {y : 𝔼 → ℝ} (hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (B : 𝔽 →ₗᵢ[ℝ] 𝔼)
    (hB : ∀ w, B w = ∑ i : Fin 6, (w i : ℝ) • e i.castSucc)
    (h : ∀ w, ⟪B w, e (Fin.last 6)⟫ = (0 : ℝ))
    (z : ℝ) (hz : 0 < 1 - z ^ 2) {Y D : 𝓗} (i : ℕ) :
    let a := e (Fin.last 6)
    let F := fun w => B (Real.sqrt (1 - z ^ 2) • w) + z • a
    (⇑Y =ᵐ[σ] fun η : 𝕋 => y (F η)) →
    (⇑D =ᵐ[σ] fun η : 𝕋 => fderiv ℝ (homExt y) (F η) a) →
    (‖(sphericalHarmonic 5 i).starProjection D‖ ^ 2 +
      sphericalEigenvalue 5 i * ‖(sphericalHarmonic 5 i).starProjection Y‖ ^ 2) / (1 - z ^ 2) ≤
      ∫ η : 𝕋, gradNormSq (homExt y) (F η) ∂σ := by
  intro a F hY hD
  let r := Real.sqrt (1 - z ^ 2)
  have hr : r ^ 2 + z ^ 2 = 1 := by rw [Real.sq_sqrt hz.le, sub_add_cancel]
  have hg := (self_cyl_smooth hy B a h (e.norm_eq_one _) r z hr).1
  have hd := pow_le_pow_left₀ (norm_nonneg _)
    ((sphericalHarmonic 5 i).norm_starProjection_apply_le D) 2
  apply (div_le_iff₀ hz).mpr
  refine (add_le_add hd (cyl_slice_angular hg hY i)).trans_eq ?_
  have hi := integrable_sphere_of_continuousOn 5 _ (continuousOn_gradNormSq hg)
  have hn : ‖D‖ ^ 2 = ∫ η, D η ^ 2 ∂σ := by
    have he : ⇑D =ᵐ[σ] ⇑D := Filter.EventuallyEq.rfl
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq D D he he]
    simp only [sq]
  rw [hn, ← integral_add (Lp.memLp D).integrable_sq hi, mul_comm, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hD] with η hη
  rw [hη, self_cyl_energy hy e B hB h r z hr η, add_sub_cancel]

end HarmonicMap
