module

public import HarmonicMap.SixSphere.SelfRotationZero

/-!
# The quadratic to fourth-degree pairing in (SN3)

III.1.18, `main.tex` lines 8760–8778. Polarize the norm formula for
the two lowerings from degree two. Applying this to the quadratic and
the twice-lowered fourth harmonic recovers the rotation pairing.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem rotation_quadratic_inner (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {φ ψ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 2) (hψ : ψ ∈ sphericalHarmonic 6 2) :
    (∑ c, ∑ d, ⟪dirStep 6 0 (e d) (dirStep 6 1 (e c) φ),
      dirStep 6 0 (e d) (dirStep 6 1 (e c) ψ)⟫) = 2 / 63 * ⟪φ, ψ⟫ := by
  have hnorm {z : 𝓛} (hz : z ∈ sphericalHarmonic 6 2) :
      (∑ c, ∑ d, ‖dirStep 6 0 (e d) (dirStep 6 1 (e c) z)‖ ^ 2) = 2 / 63 * ‖z‖ ^ 2 :=
    (self_rotation_quadratic e hz).1
  have h := hnorm ((sphericalHarmonic 6 2).add_mem hφ hψ)
  simp only [map_add, norm_add_sq_real, sum_add_distrib, ← mul_sum] at h
  linear_combination (1 / 2 : ℝ) * (h - hnorm hφ - hnorm hψ)

/-- **III.1.18, (SN3).** The contraction of the two lowered arrays equals
`2 / 63` times the degree-two to degree-four pairing, for arbitrary weights. -/
theorem self_rotation_pairing (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (b : Fin 7 → Fin 7 → ℝ) (p q : Fin 7 → 𝓛)
    (hp : ∀ i, p i ∈ sphericalHarmonic 6 2) (hq : ∀ i, q i ∈ sphericalHarmonic 6 4) :
    let F := fun i c d => dirStep 6 0 (e d) (dirStep 6 1 (e c) (p i))
    let G := fun h a i c d => dirStep 6 0 (e d) (dirStep 6 1 (e c)
      (dirStep 6 2 (e i) (dirStep 6 3 (e a) (q h))))
    (∑ h, ∑ i, ∑ c, ∑ d, b i h * ⟪F i c d, G h h i c d⟫) =
      2 / 63 * ∑ i, ∑ h, b i h * ⟪sphereMul 6 (e h) (sphereMul 6 (e i) (p i)), q h⟫ := by
  intro F G
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun h _ => ?_
  simp only [F, G, ← mul_sum]
  rw [rotation_quadratic_inner e (hp i) (dirStep_mem 2 (e i) (dirStep 6 3 (e h) (q h))),
    self_rotation_lower_pair (e i) (e h) (hp i) (hq h), mul_left_comm]

end HarmonicMap
