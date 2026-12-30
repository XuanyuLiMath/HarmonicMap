module

public import HarmonicMap.SixSphere.SelfRotationSlice
public import HarmonicMap.SixSphere.SelfRotationCauchy
public import HarmonicMap.Defs.SixSphereHarmonics
import HarmonicMap.SixSphere.SelfMomentElevenAxial
import HarmonicMap.Link.ArrayCurrent

/-!
# The rotation pairing between two degrees

III.1.18, `main.tex` lines 8697–8738. Lower the higher harmonic twice
in the pairing. For each target coordinate the resulting sum is a
single transverse slice. Its estimate includes all ordered off-diagonal
entries in that column.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Move the two coordinate factors from the lower to the higher degree. -/
theorem self_rotation_lower_pair {j : ℕ} (a b : 𝔼) {φ ψ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 6 j) (hψ : ψ ∈ sphericalHarmonic 6 (j + 2)) :
    ⟪sphereMul 6 b (sphereMul 6 a φ), ψ⟫ =
      ⟪φ, dirStep 6 j a (dirStep 6 (j + 1) b ψ)⟫ := by
  rw [sphereMul_symm, ← inner_dirStep_cross a b hφ hψ,
    self_moment_eleven_adjoint a hφ (dirStep_mem _ _ _)]

/-- Mass of one degree computed in an arbitrary orthonormal target basis. -/
theorem self_rotation_mass {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (j : ℕ) :
    ∑ i, ‖harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)‖ ^ 2 = degreeMass u j := by
  simpa only [harmonicComponentSq_eq_normSq, degreeMass] using
    sum_harmonicComponentSq_basis (d := 6) j hu.contDiffOn f

/-- The unnormalized form of (NE1) with a skew array of squared mass at most one. -/
theorem self_rotation_adjacent {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {b : Fin 7 → Fin 7 → ℝ}
    (hb : ∀ i h, b i h = -b h i) (hb' : ∑ i, ∑ h ∈ Finset.Ioi i, b i h ^ 2 ≤ 1)
    {j : ℕ} (hj : 3 ≤ j) :
    let P := fun (k : ℕ) i => harmonicProj 6 k (fun ξ => ⟪u ξ, f i⟫)
    let N := Real.sqrt 63 * ∑ i, ∑ h, b i h *
      ⟪sphereMul 6 (e h) (sphereMul 6 (e i) (P j i)), P (j + 2) h⟫
    N ^ 2 ≤ 63 * (18 / 65) * (((j : ℝ) + 2) * (j + 1) / ((2 * j + 9) * (2 * j + 7))) *
      degreeMass u j * degreeMass u (j + 2) := by
  intro P N
  let R := fun i h => dirStep 6 j (e i) (dirStep 6 (j + 1) (e h) (P (j + 2) h))
  have hP (k i) : P k i ∈ sphericalHarmonic 6 k := harmonicProj_mem _ _ _
  have hN : N = Real.sqrt 63 * ∑ i, ∑ h, b i h * ⟪P j i, R i h⟫ := by
    unfold N
    apply congrArg (Real.sqrt 63 * ·)
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun h _ => ?_
    rw [self_rotation_lower_pair _ _ (hP j i) (hP (j + 2) h)]
  have ht := Finset.sum_le_sum (s := Finset.univ) fun h _ =>
    self_rotation_slice hj e h (hP (j + 2) h)
  rw [← Finset.mul_sum] at ht
  have h := (self_rotation_cauchy hb hb' (P j) R).trans
    (mul_le_mul_of_nonneg_left ht (Finset.sum_nonneg fun i _ => sq_nonneg _))
  have hm (k : ℕ) : ∑ i, ‖P k i‖ ^ 2 = degreeMass u k := self_rotation_mass hu f k
  rw [hm, hm] at h
  rw [hN, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 63)]
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 63)).trans_eq (by ring)

end HarmonicMap
