module

public import HarmonicMap.SixSphere.SelfOddTriple
import HarmonicMap.Analysis.L2Parseval
import HarmonicMap.Sphere.FirstMoment
import HarmonicMap.Sphere.Isometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orthogonality of the two strong cubic profiles

III.3B.3, `main.tex` lines 12284–12362, in the proof of (RE12).
For a homogeneous quartic P in the six strong coordinates, integration by
parts along the last axis gives 11 times the moment of z²P equal to that
of P. Here P is a linear coordinate times the angular-three cubic.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ
local notation "z₇" => Fin.last 6

private theorem odd_strong_derivative (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (i j : Fin 6) (c : ℝ) (w : Fin 6 → ℝ) (ξ : 𝕊) :
    let X := fun k (y : 𝔼) => (⟪y, e k⟫ : ℝ)
    let Q := fun y => ∑ k : Fin 6, w k * X k.castSucc y ^ 2
    let P := fun y => X j.castSucc y * (c * X i.castSucc y * Q y)
    let g := fun y => X z₇ y * P y
    fderiv ℝ (homExt g) ξ (e z₇) = P ξ - 5 * (X z₇ ξ * g ξ) := by
  intro X Q P g
  let L := fun k => innerSL ℝ (e k)
  have hL (k) (v : 𝔼) : L k v = X k v := by
    unfold L X
    rw [innerSL_apply_apply, real_inner_comm]
  have dX (k) : HasFDerivAt (X k) (L k) (ξ : 𝔼) := by
    rw [show X k = ⇑(L k) from funext fun v => (hL k v).symm]
    exact (L k).hasFDerivAt
  let A := ∑ k : Fin 6, (2 * w k * X k.castSucc ξ) • L k.castSucc
  have dQ : HasFDerivAt Q A (ξ : 𝔼) := by
    apply HasFDerivAt.fun_sum
    intro k _
    refine (((dX k.castSucc).pow 2).const_mul (w k)).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  have hA : A (e z₇) = 0 := by
    simp only [A, sum_apply, smul_apply, smul_eq_mul, L, innerSL_apply_apply,
      e.inner_eq_ite, Fin.castSucc_ne_last, ite_false, mul_zero, sum_const_zero]
  have hA' : A ξ = 2 * Q ξ := by
    simp only [A, sum_apply, smul_apply, smul_eq_mul, hL, Q, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  let B := X j.castSucc ξ • ((c * X i.castSucc ξ) • A + Q ξ • (c • L i.castSucc)) +
    (c * X i.castSucc ξ * Q ξ) • L j.castSucc
  have dP : HasFDerivAt P B (ξ : 𝔼) :=
    (dX j.castSucc).mul (((dX i.castSucc).const_mul c).mul dQ)
  have dg : HasFDerivAt g (X z₇ ξ • B + P ξ • L z₇) (ξ : 𝔼) := (dX z₇).mul dP
  have hx (k : Fin 6) : X k.castSucc (e z₇) = 0 := by
    unfold X
    rw [e.inner_eq_ite, ite_eq_right (Ne.symm (Fin.castSucc_ne_last k))]
  have hz : X z₇ (e z₇) = 1 := e.inner_eq_one _
  rw [fderiv_homExt_of_differentiableAt ξ.2 dg.differentiableAt, dg.fderiv]
  simp only [B, add_apply, smul_apply, smul_eq_mul, map_sub, map_smul, hA, hA', hL, hx, hz,
    show ⟪(ξ : 𝔼), e z₇⟫ = X z₇ ξ from rfl, g, P]
  ring

/-- A cubic harmonic in the first six coordinates pairs to zero with each
normalized angular-one cubic. -/
theorem self_odd_strong_orthogonal (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (i j : Fin 6) (c : ℝ) (w : Fin 6 → ℝ) {U F : 𝓛}
    (hu : ⇑U =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e j.castSucc⟫ *
      (⟪(ξ : 𝔼), e z₇⟫ ^ 2 - 1 / 9))
    (hf : ⇑F =ᵐ[μ] fun ξ => c * ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (∑ k : Fin 6, w k * ⟪(ξ : 𝔼), e k.castSucc⟫ ^ 2))
    (hF : F ∈ sphericalHarmonic 6 3) : ⟪U, F⟫ = 0 := by
  let X := fun k (y : 𝔼) => (⟪y, e k⟫ : ℝ)
  let Q := fun y => ∑ k : Fin 6, w k * X k.castSucc y ^ 2
  let P := fun y => X j.castSucc y * (c * X i.castSucc y * Q y)
  let g := fun y => X z₇ y * P y
  have cX (k) : ContDiff ℝ ∞ (X k) := contDiff_id.inner ℝ contDiff_const
  have cQ : ContDiff ℝ ∞ Q :=
    ContDiff.sum fun k _ => contDiff_const.mul ((cX k.castSucc).pow 2)
  have cP : ContDiff ℝ ∞ P :=
    (cX j.castSucc).mul ((contDiff_const.mul (cX i.castSucc)).mul cQ)
  have cg : ContDiff ℝ ∞ g := (cX z₇).mul cP
  have iP : Integrable (fun ξ : 𝕊 => P ξ) μ :=
    integrable_sphere_of_continuous 6 _ (cP.continuous.comp continuous_subtype_val)
  have ig : Integrable (fun ξ : 𝕊 => X z₇ ξ * g ξ) μ :=
    integrable_sphere_of_continuous 6 _ (((cX z₇).mul cg).continuous.comp continuous_subtype_val)
  have hP : (∫ ξ : 𝕊, P ξ ∂μ) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) (self_odd_linear_zero e hF j.castSucc)
    filter_upwards [hf] with ξ hξ
    exact congrArg (X j.castSucc ξ * ·) hξ.symm
  have hD (ξ : 𝕊) : fderiv ℝ (homExt g) ξ (e z₇) = P ξ - 5 * (X z₇ ξ * g ξ) :=
    odd_strong_derivative e i j c w ξ
  have h := sphere_integral_fderiv_homExt_apply (d := 6)
    (contDiffOn_homExt_of_contDiffOn cg.contDiffOn) (e z₇)
  simp_rw [hD] at h
  rw [integral_sub iP (ig.const_mul 5), integral_const_mul, hP] at h
  have hg : (∫ ξ : 𝕊, X z₇ ξ * g ξ ∂μ) = 0 := by
    change 0 - 5 * (∫ ξ : 𝕊, X z₇ ξ * g ξ ∂μ) =
      (6 : ℕ) * (∫ ξ : 𝕊, X z₇ ξ * g ξ ∂μ) at h
    rw [Nat.cast_ofNat] at h
    linarith only [h]
  calc
    _ = ∫ ξ : 𝕊, Real.sqrt (6237 / 16) * (X z₇ ξ * g ξ - (1 / 9) * P ξ) ∂μ := by
      rw [inner_eq_integral_of_aeeq U F hu hf]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      unfold g P Q X
      ring
    _ = 0 := by
      rw [integral_const_mul, integral_sub ig (iP.const_mul (1 / 9)), integral_const_mul,
        hg, hP, mul_zero, sub_zero, mul_zero]

end HarmonicMap
