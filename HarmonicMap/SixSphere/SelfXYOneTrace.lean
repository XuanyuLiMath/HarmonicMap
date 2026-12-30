module

public import HarmonicMap.SixSphere.SelfXYOneTraceBasis
public import HarmonicMap.SixSphere.SelfXYOneTraceShift
public import HarmonicMap.SixSphere.SelfAngularSmooth
import HarmonicMap.Link.ColumnForms
import Mathlib.Tactic.Ring

/-!
# Ambient and angular traces in the seventh column

III.4C.1 of `main.tex`. Projecting onto the tangent space of the
angular sphere subtracts a radial derivative. Since the ambient
extension is constant on rays, the resulting term is axial.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1

/-- Conversion of the derivative against the strong linear map to an angular trace. -/
theorem self_xy_one_trace {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (T : 𝔼 →L[ℝ] 𝔼)
    (B L : 𝔽 →ₗᵢ[ℝ] 𝔼) (P : 𝔼 →L[ℝ] 𝔽)
    (hB : ∀ y, B y = ∑ i : Fin 6, (y i : ℝ) • e i.castSucc)
    (h : ∀ y, ⟪B y, e (Fin.last 6)⟫ = (0 : ℝ))
    (ht : T (e (Fin.last 6)) = 0) (hl : ∀ y, T (B y) = L y)
    (hp : ∀ x y, ⟪P x, y⟫ = ⟪x, L y⟫)
    (r z : ℝ) (hr : r ^ 2 + z ^ 2 = 1) (η : 𝕋) :
    let a := e (Fin.last 6)
    let b := EuclideanSpace.basisFun (Fin 6) ℝ
    let F := fun y => B (r • y) + z • a
    let p := fun y => P (u (F y))
    let X := fun y => p y - y
    let V := P (conformalField u a (F η))
    r * gradInner (homExt u) (homExt fun x => T x) (F η) =
      (∑ i, ⟪fderiv ℝ (homExt X) η (b i), b i⟫) + 5 - z * ⟪(η : 𝔽), V⟫ := by
  intro a b F p X V
  let U := fun y => u (F y)
  obtain ⟨hU, hs⟩ := self_angular_smooth hu B a h (e.norm_eq_one _) r z hr
  obtain ⟨hξ, -, hd⟩ := hs η η.2
  have hc : ContDiffOn ℝ ∞ (homExt p) {0}ᶜ := contDiffOn_homExt_CLM_comp P hU
  let D := fderiv ℝ (homExt u) (F η)
  have hz : r • D (B η) = -(z • D a) := by
    have h₀ : D (F η) = 0 :=
      fderiv_homExt_apply_self_eq_zero hu.contDiffOn (ne_of_mem_sphere hξ one_ne_zero)
    rw [show F η = B (r • (η : 𝔽)) + z • a from rfl, map_add, map_smul, map_smul,
      map_smul] at h₀
    exact eq_neg_of_add_eq_zero_left h₀
  have hd' : fderiv ℝ (homExt p) η = P.comp (fderiv ℝ (homExt U) η) :=
    (P.hasFDerivAt.comp (η : 𝔽) (hasFDerivAt_homExt_sphere hU η.2)).fderiv
  have hi (i : Fin 6) : ⟪fderiv ℝ (homExt p) η (b i), b i⟫ =
      r * ⟪P (D (B (b i))), b i⟫ + z * (⟪(η : 𝔽), b i⟫ * ⟪V, b i⟫) := by
    rw [hd', ContinuousLinearMap.comp_apply, hd]
    change ⟪P (D (B (r • (b i - ⟪(η : 𝔽), b i⟫ • (η : 𝔽))))), b i⟫ = _
    rw [map_smul B, map_sub B, map_smul B, map_smul D, map_sub D, map_smul D, smul_sub,
      smul_comm r (⟪(η : 𝔽), b i⟫ : ℝ), hz]
    simp only [map_smul, map_sub, map_neg, inner_sub_left, inner_neg_left,
      real_inner_smul_left, V, conformalField, D]
    ring
  have hv : (∑ i, ⟪(η : 𝔽), b i⟫ * ⟪V, b i⟫) = ⟪(η : 𝔽), V⟫ := by
    conv_rhs => rw [← b.sum_repr' V]
    simp only [inner_sum, real_inner_smul_right, real_inner_comm V, mul_comm]
  rw [self_xy_one_trace_basis hu e T B L P hB ht hl hp hξ, self_xy_one_trace_shift hc η]
  change r * (∑ i, ⟪P (D (B (b i))), b i⟫) =
    (∑ i, ⟪fderiv ℝ (homExt p) η (b i), b i⟫) - z * ⟪(η : 𝔽), V⟫
  simp only [hi, sum_add_distrib, ← mul_sum, hv, add_sub_cancel_right]

end HarmonicMap
