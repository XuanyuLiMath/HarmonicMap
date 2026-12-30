module

public import HarmonicMap.SixSphere.SelfWHRound
public import HarmonicMap.SixSphere.SelfWHMoments
public import HarmonicMap.SixSphere.SelfWHScalar
import HarmonicMap.Calculus.HomExt
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Ring

/-!
# Projection estimate for a smooth real component

III.4A.4, `main.tex` lines 13849–13933. Apply both Parseval
identities to the scalar input and its height product. The
component can belong to either target sector.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

private theorem wh_lambda (j : ℕ) : sphericalEigenvalue 6 j = selfWRLambda j := by
  unfold sphericalEigenvalue selfWRLambda
  push_cast
  ring

private theorem wh_energy (g : 𝔼 → ℝ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    let V := fun j => harmonicComponentSq 6 j g
    Summable (fun j => selfWRLambda j * V j) ∧
      Summable (fun i => (selfWRLambda (i + 3) - 14) * V (i + 3)) := by
  intro V
  have h : Summable (fun j => selfWRLambda j * V j) := by
    simpa only [wh_lambda] using (sphere_dirichlet_parseval 6 g hg).summable
  refine ⟨h, (summable_nat_add_iff (f := fun j => (selfWRLambda j - 14) * V j) 3).mpr ?_⟩
  exact (h.sub ((sphere_l2_parseval 6 g hg).summable.mul_left 14)).congr fun j =>
    (sub_mul _ _ _).symm

/-- Scalar projection estimate, with the full series and the degree-four credit. -/
theorem self_wh_component_with_charge (sharp : Bool) {a : 𝔼} (ha : ‖a‖ = 1) {f : 𝔼 → ℝ}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ)
    {c : ℝ} (hc : 4.97 ≤ c) (hc' : c ≤ 4.971) (w : Bool) :
    let g := fun ξ : 𝔼 => ⟪ξ, a⟫ * f ξ
    let U := fun j => harmonicComponentSq 6 j f
    let V := fun j => harmonicComponentSq 6 j g
    let W := fun i => (sphericalEigenvalue 6 (i + 3) - 14) * V (i + 3)
    let Z := fun j => ∫ ξ, selfZonal j ⟪(ξ : 𝔼), a⟫ * g ξ ∂μ
    let m := ∫ ξ, f ξ ∂μ
    let b := 14 * (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) * f ξ ∂μ)
    let d : ℝ := if w then 26.25 else 0
    let k := if w then selfWHCharge sharp m b else 17 * (m + b / 5) ^ 2
    Summable U ∧ Summable W ∧
    c * (20 * V 1 - 2.5 * ∑' i, W i) + d * (∑' i, Z (2 * i + 1) ^ 2) ≤
      7.5 * ((∑' j, U j) - U 1) + k - 55 * c * V 4 := by
  intro g U V W Z m b d k
  let F := fun j => ∫ ξ, selfZonal j ⟪(ξ : 𝔼), a⟫ * f ξ ∂μ
  have hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ :=
    (contDiffOn_homExt_of_contDiffOn (contDiff_id.inner ℝ contDiff_const).contDiffOn).mul hf
  have hf' := memLp_sphere_of_continuousOn_homExt 6 f hf.continuousOn
  obtain ⟨hF, hZ, hz, ho⟩ := self_wh_round ha f hf'
  obtain ⟨h₀, h₂, h₁⟩ := self_wh_moments a (fun ξ => f ξ) Z (hz 1)
  have hu : Summable U := (sphere_l2_parseval 6 f hf).summable
  have hs : Summable (fun j => Z j ^ 2) := Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
    hZ (sphere_l2_parseval 6 g hg).summable
  have ht : Summable (fun i => Z (2 * i + 1) ^ 2) :=
    hs.comp_injective (i := fun i => 2 * i + 1) (fun _ _ h => by simpa using h)
  have hv := (wh_energy g hg).2
  unfold W
  simp only [wh_lambda]
  exact ⟨hu, hv, self_wh_scalar_with_charge sharp hc hc' w U V F Z m b hF hZ h₀ h₂ h₁ hz ho
    (wh_energy f hf).1
    hu hv ht⟩

/-- Scalar projection estimate, with the full series and the degree-four credit. -/
theorem self_wh_component {a : 𝔼} (ha : ‖a‖ = 1) {f : 𝔼 → ℝ}
    (hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ)
    {c : ℝ} (hc : 4.97 ≤ c) (hc' : c ≤ 4.971) (w : Bool) :
    let g := fun ξ : 𝔼 => ⟪ξ, a⟫ * f ξ
    let U := fun j => harmonicComponentSq 6 j f
    let V := fun j => harmonicComponentSq 6 j g
    let W := fun i => (sphericalEigenvalue 6 (i + 3) - 14) * V (i + 3)
    let Z := fun j => ∫ ξ, selfZonal j ⟪(ξ : 𝔼), a⟫ * g ξ ∂μ
    let m := ∫ ξ, f ξ ∂μ
    let b := 14 * (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) * f ξ ∂μ)
    let d : ℝ := if w then 26.25 else 0
    let k : ℝ := if w then 29 else 17
    Summable U ∧ Summable W ∧
    c * (20 * V 1 - 2.5 * ∑' i, W i) + d * (∑' i, Z (2 * i + 1) ^ 2) ≤
      7.5 * ((∑' j, U j) - U 1) + k * (m + b / 5) ^ 2 - 55 * c * V 4 := by
  simpa only [selfWHCharge, Bool.false_eq_true, ite_false, ite_mul] using
    self_wh_component_with_charge false ha hf hc hc' w

end HarmonicMap
