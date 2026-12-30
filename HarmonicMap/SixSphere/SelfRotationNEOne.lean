module

public import HarmonicMap.SixSphere.SelfRotationMass
public import HarmonicMap.SixSphere.SelfRotationCoeff

/-!
# Adjacent-degree comparison in the rotation estimate

III.1.18, `main.tex` lines 8697–8750. Normalize the two degree
masses by the energy excess and extract the spectral cost on the
higher degree. The pair array may vanish.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem rotation_normalize {t j N M Q : ℝ} (ht : 0 < t) (hj : 3 ≤ j)
    (h : N ^ 2 ≤ 63 * (18 / 65) * ((j + 2) * (j + 1) / ((2 * j + 9) * (2 * j + 7))) * M * Q) :
    ((4 * j + 14) * |N| / (18 * t)) ^ 2 ≤
      36 / 65 * (7 / 18) * ((2 * j + 7) * (j + 2) * (j + 1) /
        ((2 * j + 9) * (j - 1) * (j + 10))) * (M / t) *
        ((j + 2) * (j + 2 + 5) - 24) * (Q / t) := by
  have hj0 : 0 ≤ j := by linarith only [hj]
  have hj1 : 0 < j - 1 := by linarith only [hj]
  rw [div_pow, mul_pow, sq_abs]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (sq_nonneg _)) (sq_nonneg _)).trans_eq ?_
  field_simp
  ring

/-- **(NE1)** in an arbitrary pair of orthonormal bases, for degrees three and above. -/
theorem self_rotation_ne_one {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (ht : 6 < linkEnergy u) (x : Fin 7 → ℝ)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {b : Fin 7 → Fin 7 → ℝ}
    (hb : ∀ i h, b i h = -b h i) (hb' : ∑ i, ∑ h ∈ Finset.Ioi i, b i h ^ 2 ≤ 1)
    {j : ℕ} (hj : 3 ≤ j) :
    let D := sixHarmonics u x
    let P := fun (k : ℕ) i => harmonicProj 6 k (fun ξ => ⟪u ξ, f i⟫)
    let N := Real.sqrt 63 * ∑ i, ∑ h, b i h *
      ⟪sphereMul 6 (e h) (sphereMul 6 (e i) (P j i)), P (j + 2) h⟫
    let c := 36 / 65 * (7 / 18) * ((2 * (j : ℝ) + 7) * (j + 2) * (j + 1) /
      ((2 * j + 9) * (j - 1) * (j + 10)))
    ((4 * (j : ℝ) + 14) * |N| / (18 * D.t)) ^ 2 ≤
      c * D.q j * (sphericalEigenvalue 6 (j + 2) - 24) * D.q (j + 2) := by
  intro D P N c
  have hlam : sphericalEigenvalue 6 (j + 2) = ((j : ℝ) + 2) * (j + 2 + 5) := by
    unfold sphericalEigenvalue
    push_cast
    ring
  rw [hlam]
  have hq (k : ℕ) (hk : k ≠ 1) : D.q k = degreeMass u k / (linkEnergy u - 6) :=
    ite_eq_right hk
  rw [hq _ (by omega : j ≠ 1), hq _ (by omega : j + 2 ≠ 1)]
  exact rotation_normalize (sub_pos.mpr ht) (by exact_mod_cast hj : (3 : ℝ) ≤ j)
    (self_rotation_adjacent hu e f hb hb' hj)

end HarmonicMap
