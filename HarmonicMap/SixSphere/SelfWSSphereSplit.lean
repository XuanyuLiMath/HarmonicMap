module

public import HarmonicMap.Defs.SelfWS
import HarmonicMap.SixSphere.DegreeSums
import HarmonicMap.SixSphere.SelfCylSummable
import HarmonicMap.SixSphere.SelfMomentPairDegree
import HarmonicMap.SixSphere.SelfRotationMass
import Mathlib.Tactic.Ring

/-!
# Separating the weak spherical penalty

III.4G.4 of `main.tex`, item 4. In (RE11) split the high even degrees
and the reflected quadratic term between the strong target coordinates
and the last coordinate. The remaining weak terms already have this form.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

private theorem ws_sphere_tail {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let J := fun j i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 4) * degreeMass u (2 * i + 4)) =
      (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 4) *
        selfOddMass (selfStrongTarget (J (2 * i + 4)))) +
      ∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 4) * ‖J (2 * i + 4) (Fin.last 6)‖ ^ 2 := by
  intro J
  let y := fun ξ : 𝔼 => (⟪u ξ, f (Fin.last 6)⟫ : ℝ)
  have hy : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ := hu.contDiffOn.inner ℝ contDiffOn_const
  have hi : Function.Injective (fun i : ℕ => 2 * i + 4) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (Nat.add_right_cancel h)
  have hs : Summable (fun i : ℕ => sphericalEigenvalue 6 (2 * i + 4) *
      degreeMass u (2 * i + 4)) := (degreeMass_sums hu).2.1.summable.comp_injective hi
  have hw : Summable (fun i : ℕ => sphericalEigenvalue 6 (2 * i + 4) *
      ‖J (2 * i + 4) (Fin.last 6)‖ ^ 2) :=
    (self_cyl_summable hy (z := fun _ => 0) (fun _ => le_rfl) (fun _ => sq_nonneg _)).1
  rw [← sub_eq_iff_eq_add, ← hs.tsum_sub hw]
  apply tsum_congr
  intro i
  have hm : degreeMass u (2 * i + 4) = selfOddMass (J (2 * i + 4)) :=
    (self_rotation_mass hu f _).symm
  rw [hm, self_moment_pair_mass, mul_add, add_sub_cancel_right]

/-- The strong terms and the weak spherical penalty recover the indicated terms of (RE11). -/
theorem self_ws_sphere_split {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (T : 𝓛 →ₗᵢ[ℝ] 𝓛) (A t δ : ℝ) :
    let J := fun j i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    let V := fun i => J (2 * i + 3)
    let W := fun i => selfWeakTarget (V i)
    let φ := V 0 (Fin.last 6)
    let p := (2 : ℝ)⁻¹ • (φ + T φ)
    let q := (2 : ℝ)⁻¹ • (φ - T φ)
    let Z := (∫ ξ, selfZonal 3 ⟪(ξ : 𝔼), e (Fin.last 6)⟫ * φ ξ ∂μ) ^ 2
    let Rw := 12 * ‖p‖ ^ 2 + 6 * (1 - δ) * ‖q‖ ^ 2 + 6 * δ * Z
    let Rᵧ := Rw + 0.671 * (34 * selfOddMass (W 1) + ∑' i : ℕ,
      (2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) * selfOddMass (W (i + 2)))
    A * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 4) * degreeMass u (2 * i + 4)) +
      8.88 * A * selfOddMass (selfRadialOdd T (J 2)) +
      1.644 * t * selfEvenAngularMass e (selfWeakTarget (selfRadialEven T (J 2))) + t * Rᵧ =
    A * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 4) *
      selfOddMass (selfStrongTarget (J (2 * i + 4)))) +
      8.88 * A * selfOddMass (selfStrongTarget (selfRadialOdd T (J 2))) +
      selfWSSphere u e f T A t δ := by
  intro J V W φ p q Z Rw Rᵧ
  have h : selfWSSphere u e f T A t δ =
      A * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 4) * ‖J (2 * i + 4) (Fin.last 6)‖ ^ 2) +
      8.88 * A * ‖selfRadialOdd T (J 2) (Fin.last 6)‖ ^ 2 +
      1.644 * t * selfEvenAngularMass e (selfWeakTarget (selfRadialEven T (J 2))) + t * Rᵧ := rfl
  rw [h, self_moment_pair_mass (selfRadialOdd T (J 2)), ws_sphere_tail hu f]
  ring

end HarmonicMap
