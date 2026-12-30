module

public import HarmonicMap.SixSphere.SelfWHComponent
public import HarmonicMap.SixSphere.DegreeSums
import HarmonicMap.SixSphere.SelfWHSum
import HarmonicMap.Link.ArrayCurrent
import HarmonicMap.Calculus.HomExt
import Mathlib.Tactic.Ring

/-!
# Projection estimate in an arbitrary target frame

III.4A.4, `main.tex` lines 13849–13933. Identify the vector
moments and the spectral sums before collecting the costs.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)

private theorem wh_moment_inner {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u) (v : 𝔼)
    {w : 𝕊 → ℝ} (hw : Continuous w) :
    ⟪∫ ξ, w ξ • u ξ ∂μ, v⟫ = ∫ ξ, w ξ * ⟪u ξ, v⟫ ∂μ := by
  have cu : Continuous fun ξ : 𝕊 => u ξ := continuous_sphere_restrict hu.contDiffOn.continuousOn
  have hi : Integrable (fun ξ : 𝕊 => w ξ • u ξ) μ :=
    integrable_sphere_of_continuous 6 _ (hw.smul cu)
  rw [real_inner_comm, ← integral_inner hi]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  dsimp only
  rw [real_inner_smul_right, real_inner_comm]

/-- The component estimate summed over six strong directions and one weak direction. -/
theorem self_wh_frame_with_charge (sharp : Bool)
    {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u) {a : 𝔼} (ha : ‖a‖ = 1)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) {c : ℝ} (hc : 4.97 ≤ c) (hc' : c ≤ 4.971) :
    let g := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ) • u ξ
    let W := fun j => (sphericalEigenvalue 6 (j + 3) - 14) * degreeMass g (j + 3)
    let Z := fun j => ∫ ξ, selfZonal j ⟪(ξ : 𝔼), a⟫ *
      (⟪(ξ : 𝔼), a⟫ * ⟪u ξ, f (Fin.last 6)⟫) ∂μ
    let b := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let P : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let q := selfWHCharge sharp ⟪sphereAverage u, f (Fin.last 6)⟫ ⟪b, f (Fin.last 6)⟫
    c * (20 * degreeMass g 1 - 2.5 * ∑' j, W j) + 26.25 * (∑' i, Z (2 * i + 1) ^ 2) ≤
      7.5 * (1 - firstHarmonicMass u) + 17 * ‖P (sphereAverage u) + (0.2 : ℝ) • P b‖ ^ 2 +
        q - 55 * c * degreeMass g 4 := by
  intro g W Z b P q
  let t := fun (i : Fin 7) (ξ : 𝔼) => (⟪u ξ, f i⟫ : ℝ)
  let s := fun (i : Fin 7) (ξ : 𝔼) => ⟪ξ, a⟫ * t i ξ
  let U := fun i j => harmonicComponentSq 6 j (t i)
  let V := fun i j => harmonicComponentSq 6 j (s i)
  let T := fun i j => (sphericalEigenvalue 6 (j + 3) - 14) * V i (j + 3)
  let H := fun i j => ∫ ξ, selfZonal j ⟪(ξ : 𝔼), a⟫ * s i ξ ∂μ
  let X := fun i => ∑' j, H i (2 * j + 1) ^ 2
  let M := fun i => (⟪sphereAverage u, f i⟫ : ℝ)
  let B := fun i => (⟪b, f i⟫ : ℝ)
  have ht (i : Fin 7) : ContDiffOn ℝ ∞ (homExt (t i)) {0}ᶜ :=
    hu.contDiffOn.inner ℝ contDiffOn_const
  have hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ :=
    (contDiffOn_homExt_of_contDiffOn (contDiff_id.inner ℝ contDiff_const).contDiffOn).smul
      hu.contDiffOn
  have hU (j : ℕ) : ∑ i, U i j = degreeMass u j :=
    sum_harmonicComponentSq_basis j hu.contDiffOn f
  have hV (j : ℕ) : ∑ i, V i j = degreeMass g j := by
    simpa only [degreeMass, V, s, t, g, real_inner_smul_left] using
      sum_harmonicComponentSq_basis j hg f
  have hT (j : ℕ) : ∑ i, T i j = W j := by
    unfold T W
    rw [← Finset.mul_sum, hV]
  have hM (i : Fin 7) : M i = ∫ ξ, t i ξ ∂μ := by
    simpa only [M, t, one_smul, one_mul, sphereAverage] using
      wh_moment_inner hu (f i) (w := fun _ => 1) continuous_const
  have hB (i : Fin 7) :
      B i = 14 * (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) * t i ξ ∂μ) := by
    unfold B b
    rw [real_inner_smul_left, wh_moment_inner hu (f i)
      (w := fun ξ => ⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7)
      (((continuous_subtype_val.inner continuous_const).pow 2).sub continuous_const)]
  have hP : ‖P (sphereAverage u) + (0.2 : ℝ) • P b‖ ^ 2 =
      ∑ i : Fin 6, (M i.castSucc + B i.castSucc / 5) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (M i.castSucc + 0.2 * B i.castSucc) ^ 2 = _
    ring
  rw [hP, ← (degreeMass_sums hu).2.2.2.1]
  apply self_wh_sum_with_charge sharp U V T X M B (degreeMass u) (degreeMass g) W c
    hU hV hT (degreeMass_sums hu).1
  intro i
  rw [hM, hB]
  simpa only [decide_eq_true_eq] using
    self_wh_component_with_charge sharp ha (ht i) hc hc' (decide (i = Fin.last 6))

/-- The component estimate summed over six strong directions and one weak direction. -/
theorem self_wh_frame {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u) {a : 𝔼} (ha : ‖a‖ = 1)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) {c : ℝ} (hc : 4.97 ≤ c) (hc' : c ≤ 4.971) :
    let g := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ) • u ξ
    let W := fun j => (sphericalEigenvalue 6 (j + 3) - 14) * degreeMass g (j + 3)
    let Z := fun j => ∫ ξ, selfZonal j ⟪(ξ : 𝔼), a⟫ *
      (⟪(ξ : 𝔼), a⟫ * ⟪u ξ, f (Fin.last 6)⟫) ∂μ
    let b := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
    let P : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
    let v := ⟪sphereAverage u, f (Fin.last 6)⟫ + ⟪b, f (Fin.last 6)⟫ / 5
    c * (20 * degreeMass g 1 - 2.5 * ∑' j, W j) + 26.25 * (∑' i, Z (2 * i + 1) ^ 2) ≤
      7.5 * (1 - firstHarmonicMass u) + 17 * ‖P (sphereAverage u) + (0.2 : ℝ) • P b‖ ^ 2 +
        29 * v ^ 2 - 55 * c * degreeMass g 4 := by
  exact self_wh_frame_with_charge false hu ha f hc hc'

end HarmonicMap
