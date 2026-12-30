module

public import HarmonicMap.Defs.SelfCyl
import HarmonicMap.SixSphere.SelfAngularCoordinates
import HarmonicMap.SixSphere.SelfCylEnergy
import HarmonicMap.SixSphere.SelfOddReflection
import HarmonicMap.Sphere.HarmonicPoly
import HarmonicMap.Sphere.RoundHarmonics
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith

/-!
# Reflection on a fixed round and angular degree

III.2A.1, III.3C.5 and III.4E.3 of `main.tex`, lines 10425–10468,
12840–12866 and 15336–15350. Axial reflection is the composition of
angular and round antipodal maps, so their two signs multiply.
-/

open MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "𝓗" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem cyl_antipodal {d j : ℕ} {f : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {φ : Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))}
    (hp : φ ∈ sphericalHarmonic d j) (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ)
    (he : ⇑φ =ᵐ[sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))] fun ξ => f ξ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (hx : x ∈ sphere 0 1) :
    f (-x) = (-1 : ℝ) ^ j * f x := by
  have : (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))).IsOpenPosMeasure := by
    unfold sphereMeasure
    exact Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
  obtain ⟨P, hP, -, hφ⟩ := exists_harmonicPoly_of_mem hp
  have h := Measure.eq_of_ae_eq (he.symm.trans hφ)
    (continuous_sphere_restrict hf.continuousOn)
    (continuous_sphere_restrict (contDiffOn_homExt_evalPoly d P).continuousOn)
  have hval (v : EuclideanSpace ℝ (Fin (d + 1))) (hv : v ∈ sphere 0 1) :
      f v = MvPolynomial.eval (fun i => v i) P := congrFun h ⟨v, hv⟩
  rw [hval (-x) (by simpa [mem_sphere_zero_iff_norm] using hx), hval x hx]
  have hs := hP.eval_smul (-1 : ℝ) (fun i => x i)
  have hn : ((-1 : ℝ) • fun i => x i) = (fun i => (-x) i) := by funext i; simp
  rwa [hn] at hs

private theorem cyl_reflect_point (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (R : 𝔼 ≃ₗᵢ[ℝ] 𝔼)
    (he : ∀ x : 𝔼, ∀ i, ⟪R x, e i⟫ = (if Fin.last 6 = i then (-1 : ℝ) else 1) * ⟪x, e i⟫)
    (ξ : 𝕊) :
    let I := fun w : 𝔽 => ∑ i : Fin 6, (w i : ℝ) • e i.castSucc
    let F := fun (z : ℝ) (w : 𝔽) => I (Real.sqrt (1 - z ^ 2) • w) + z • e (Fin.last 6)
    ∃ z ∈ Icc (-1 : ℝ) 1, ∃ w ∈ sphere (0 : 𝔽) 1, F z w = ξ ∧ R ξ = -F z (-w) := by
  intro I F
  obtain ⟨B, P, hB, -, hP, hx, -, -, hn⟩ := self_angular_coordinates e
  let z := (⟪(ξ : 𝔼), e (Fin.last 6)⟫ : ℝ)
  have hr : ‖P ξ‖ ^ 2 + z ^ 2 = 1 := by
    rw [← hn, mem_sphere_zero_iff_norm.mp ξ.2, one_pow]
  have hz : z ∈ Icc (-1 : ℝ) 1 :=
    ⟨by nlinarith only [hr, sq_nonneg ‖P ξ‖], by nlinarith only [hr, sq_nonneg ‖P ξ‖]⟩
  obtain ⟨w, hw, hw'⟩ : ∃ w : 𝔽, ‖w‖ = 1 ∧ ‖P ξ‖ • w = P ξ := by
    by_cases h : P ξ = 0
    · exact ⟨EuclideanSpace.single 0 1, by simp, by simp [h]⟩
    exact ⟨‖P ξ‖⁻¹ • P ξ, norm_smul_inv_norm h, smul_inv_smul₀ (norm_ne_zero_iff.mpr h) _⟩
  have hq : P (R ξ) = P ξ := by
    ext i
    rw [hP, hP, he, ite_eq_right (Fin.castSucc_lt_last i).ne', one_mul]
  have hs : Real.sqrt (1 - z ^ 2) = ‖P ξ‖ := by
    rw [← eq_sub_of_add_eq hr, Real.sqrt_sq (norm_nonneg _)]
  refine ⟨z, hz, w, mem_sphere_zero_iff_norm.mpr hw, ?_, ?_⟩
  · unfold F I
    rw [hs, hw', ← hB]
    exact (hx ξ).symm
  · refine (hx (R ξ)).trans ?_
    unfold F I
    rw [hq, he, ite_eq_left rfl, hs, smul_neg, hw', ← hB, map_neg, neg_add, neg_neg,
      neg_one_mul, neg_smul]

/-- The axial involution acts by the product of the round and angular parity signs. -/
theorem self_cyl_reflect (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hS : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hM : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {j i : ℕ} {φ : 𝓛} {U : ℝ → 𝓗} (hp : φ ∈ sphericalHarmonic 6 j)
    (hu : selfCylProfile e φ U) (hi : ∀ z ∈ Icc (-1 : ℝ) 1, U z ∈ sphericalHarmonic 5 i) :
    T φ = ((-1 : ℝ) ^ (j + i)) • φ := by
  obtain ⟨R, -, he, ht⟩ := self_odd_reflection e hS h₀ hM
  obtain ⟨f, hf, hφ, hU⟩ := hu
  obtain ⟨B, hB, ho, -⟩ := self_angular_frame e
  apply Lp.ext
  filter_upwards [ht j φ hp f hφ, hφ, Lp.coeFn_smul ((-1 : ℝ) ^ (j + i)) φ] with ξ h₁ h₂ h₃
  obtain ⟨z, hz, w, hw, hξ, hr⟩ := cyl_reflect_point e R he ξ
  have hz' : 0 ≤ 1 - z ^ 2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr hz.1)]
  have hs : Real.sqrt (1 - z ^ 2) ^ 2 + z ^ 2 = 1 := by
    rw [Real.sq_sqrt hz', sub_add_cancel]
  have hg := self_cyl_smooth hf B _ ho (e.norm_eq_one _) _ _ hs
  have hη := hU z hz
  simp only [← hB] at hξ hr hη
  have hn := cyl_antipodal (hi z hz) hg.1 hη w hw
  have hw' : -w ∈ sphere (0 : 𝔽) 1 := by simpa [mem_sphere_zero_iff_norm] using hw
  rw [h₁, h₃, Pi.smul_apply, smul_eq_mul, h₂, hr, cyl_antipodal hp hf hφ _ (hg.2 (-w) hw').1,
    hn, ← hξ, pow_add, mul_assoc]

end HarmonicMap
