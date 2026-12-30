module

public import HarmonicMap.SixSphere.SelfTraceMass
import HarmonicMap.Link.ArrayCurrent

/-!
# One-index quadratic mass in the singular frame

III.1.18, `main.tex` lines 8799–8818. Keep the weighted sum of the
squared norms of the quadratic slices, evaluated in any target basis.
The identity is also valid when the quadratic mass vanishes.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem rotation_dir_mass {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (a : 𝔼) :
    ∑ i, ‖dirStep 6 1 a (harmonicProj 6 2 (fun ξ => ⟪u ξ, f i⟫))‖ ^ 2 =
      ∑ α, ‖dirStep 6 1 a (componentClass 2 u α)‖ ^ 2 := by
  let T : 𝔼 →L[ℝ] 𝓛 := ∑ i : Fin 7,
    (EuclideanSpace.proj i : 𝔼 →L[ℝ] ℝ).smulRight (componentClass 2 u i)
  have hT (v : 𝔼) : T v = ∑ i, v i • componentClass 2 u i := by
    simp only [T, sum_apply, ContinuousLinearMap.smulRight_apply]
    rfl
  have hp (v : 𝔼) : harmonicProj 6 2 (fun ξ => ⟪u ξ, v⟫) = T v :=
    (harmonicProj_inner_const 2 hu.contDiffOn v).trans (hT v).symm
  simp_rw [hp]
  have h := sum_normSq_apply_orthonormalBasis f (EuclideanSpace.basisFun (Fin 7) ℝ)
    (dirStep 6 1 a ∘L T)
  simp only [ContinuousLinearMap.comp_apply] at h
  rw [h]
  refine sum_congr rfl fun i _ => ?_
  rw [hT, sum_eq_single i]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

/-- The weight θ applied to the quadratic mass of the whole target. -/
theorem self_rotation_theta {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) :
    let P := fun i => harmonicProj 6 2 (fun ξ => ⟪u ξ, f i⟫)
    let F := fun i c d => dirStep 6 0 (e d) (dirStep 6 1 (e c) (P i))
    (∑ i, ∑ c, x c * ∑ d, ‖F i c d‖ ^ 2) =
      2 / 63 * ((sixHarmonics u x).θ * degreeMass u 2) := by
  intro P F
  have hθ : (sixHarmonics u x).θ * degreeMass u 2 = 9 / 2 * loweredTensor u 1 := by
    have hD := (degree_lowered u hs 1).1
    push_cast at hD
    linarith only [hD, (theta_mul u ht x).1]
  have hT : loweredTensor u 1 = ∑ i, x i * ∑ α, ‖dirStep 6 1 (e i) (componentClass 2 u α)‖ ^ 2 := by
    rw [loweredTensor, Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by
      rw [tensorStep_frame_expand 1 (componentClass 2 u) β α]]
    exact frame_sum_normSq (frame_hyp hF hs) (fun i α => dirStep 6 1 (e i) (componentClass 2 u α))
  have hrow (i c) : ∑ d, ‖F i c d‖ ^ 2 = 1 / 7 * ‖dirStep 6 1 (e c) (P i)‖ ^ 2 := by
    have h := (sum_normSq_dirStep e 0 (dirStep_mem 1 (e c) (P i))).1
    push_cast at h
    unfold F
    linarith only [h]
  rw [hθ, hT, sum_comm]
  calc
    _ = 1 / 7 * ∑ c, x c * ∑ α, ‖dirStep 6 1 (e c) (componentClass 2 u α)‖ ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun c _ => ?_
      simp only [hrow, ← mul_sum]
      rw [← rotation_dir_mass hu f, mul_left_comm (1 / 7 : ℝ)]
    _ = _ := by ring

end HarmonicMap
