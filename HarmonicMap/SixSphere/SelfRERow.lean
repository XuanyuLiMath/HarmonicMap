module

public import HarmonicMap.SixSphere.SelfRECubic
public import HarmonicMap.SixSphere.SelfREPairing
import HarmonicMap.Link.ArrayCurrent
import HarmonicMap.Analysis.QuadraticLadder
import HarmonicMap.SixSphere.CubicMoments
import HarmonicMap.Sphere.LadderPolar
import HarmonicMap.Sphere.QuadraticEnergy
import HarmonicMap.Sphere.QuadraticMoment

/-!
# A row of the projected cubic

III.3A.2–3A.3, `main.tex` lines 11952–12061. In the matched bases
the two linear factors come from a common coordinate. This reduces
one row of the mixed multiplier to a single diagonal quadratic,
without dividing by either singular value.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

private theorem re_one_class {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i) (i : Fin 7) :
    ⇑(harmonicProj 6 1 (fun ξ => ⟪u ξ, f i⟫)) =ᵐ[μ]
      fun ξ => α i * ⟪(ξ : 𝔼), e i⟫ := by
  rw [harmonicProj_inner_const 1 hu.contDiffOn]
  filter_upwards [eta_ae (u := u) 1 (f i), harmonicPart_one_ae hu.contDiffOn] with ξ h h₁
  rw [h, h₁, ← ContinuousLinearMap.adjoint_inner_right, hA i, real_inner_smul_right]

private theorem re_row_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : Fin 7 → E →L[ℝ] E) (w : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ)
    (α : Fin 7 → ℝ) (i : Fin 7) (V : Fin 7 → E) (φ : E) (hV : V i = α i • φ)
    (hcross : ∀ j, M i (V j) = α j • M j φ)
    (hcomm : ∀ j, M i (M j (V j)) = M j (M i (V j))) :
    (∑ j, w j • M j (M j (V i))) - (16 : ℝ) • (∑ j, b j i • M i (M j (V j))) =
      ∑ j, (α i * w j - 16 * (b j i * α j)) • M j (M j φ) := by
  rw [smul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [hcomm, hcross, hV]
  simp only [map_smul, smul_smul, sub_smul]
  rw [mul_comm (w j) (α i)]

private theorem re_row_reduce {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    (w : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (i : Fin 7)
    {φ : 𝓛} (hφ : ⇑φ =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), e i⟫) :
    let V := fun j => harmonicProj 6 1 (fun ξ => ⟪u ξ, f j⟫)
    let c := fun j => α i * w j - 16 * (b j i * α j)
    selfREField e (Matrix.diagonal w) b 16 V i =
      quadraticOp (fun j => sphereMul 6 (e j)) c φ := by
  intro V c
  have hV : V i = α i • φ := by
    apply Lp.ext
    filter_upwards [re_one_class hu hA i, hφ, Lp.coeFn_smul (α i) φ] with ξ hv hξ hs
    rw [hs, Pi.smul_apply, smul_eq_mul, hξ]
    exact hv
  have hcross (j : Fin 7) :
      sphereMul 6 (e i) (V j) = α j • sphereMul 6 (e j) φ := by
    apply Lp.ext
    filter_upwards [coeFn_sphereMul 6 (e i) (V j), re_one_class hu hA j,
      Lp.coeFn_smul (α j) (sphereMul 6 (e j) φ), coeFn_sphereMul 6 (e j) φ, hφ]
      with ξ h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₃, Pi.smul_apply, smul_eq_mul, h₄, h₅]
    change V j ξ = _ at h₂
    rw [h₂]
    ring
  rw [self_re_field_diagonal, quadraticOp_apply, selfRESkew, quadraticOp_apply]
  exact re_row_sum (fun j => sphereMul 6 (e j)) w b α i V φ hV hcross
    (fun j => sphereMul_comm (e i) (e j) (V j))

/-- The row expression for the projected field, including its exact norm. -/
theorem self_re_row {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    (w : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) (i : Fin 7) :
    let V := fun j => harmonicProj 6 1 (fun ξ => ⟪u ξ, f j⟫)
    let c := fun j => α i * w j - 16 * (b j i * α j)
    let m := ((∑ j, c j) + 2 * c i) / 9
    let P := (sphericalHarmonic 6 3).starProjection (selfREField e (Matrix.diagonal w) b 16 V i)
    (⇑P =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), e i⟫ *
      ((∑ j, c j * ⟪(ξ : 𝔼), e j⟫ ^ 2) - m)) ∧
    ‖P‖ ^ 2 = 2 / 693 * ((∑ j, c j ^ 2) + 2 * c i ^ 2 - 9 * m ^ 2) := by
  intro V c m P
  obtain ⟨φ, hm, hφ, -⟩ := exists_linear_mem (d := 6) (e i)
  have hP : P = (sphericalHarmonic 6 3).starProjection
      (quadraticOp (fun j => sphereMul 6 (e j)) c φ) := by
    unfold P
    rw [re_row_reduce hu hA w b i hφ]
  have hc := self_re_cubic e i hm hφ c
  rw [hP]
  refine ⟨?_, hc.2⟩
  rw [hc.1]
  let A := quadraticOp (fun j => sphereMul 6 (e j)) c
  filter_upwards [Lp.coeFn_sub (A φ) (m • φ), Lp.coeFn_smul m φ, hφ,
    coeFn_quadraticOp e c φ] with ξ hs hm' hξ ha
  change (A φ - m • φ) ξ = _
  rw [hs, Pi.sub_apply, hm', Pi.smul_apply, smul_eq_mul]
  unfold A
  rw [ha, hξ]
  ring

end HarmonicMap
