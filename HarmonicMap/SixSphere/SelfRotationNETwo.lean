module

public import HarmonicMap.SixSphere.SelfRotationNEOne
public import HarmonicMap.SixSphere.SelfRotationOdd
import HarmonicMap.SixSphere.DegreeSums

/-!
# Odd degrees in the rotation identity

III.1.18, `main.tex` lines 8740–8756. Combine the adjacent-degree
bound with the odd mass and spectral tail.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- **(NE2)** for the normalized sum over odd degrees at least three. -/
theorem self_rotation_ne_two {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (ht : 6 < linkEnergy u) (x : Fin 7 → ℝ)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {b : Fin 7 → Fin 7 → ℝ}
    (hb : ∀ i h, b i h = -b h i) (hb' : ∑ i, ∑ h ∈ Finset.Ioi i, b i h ^ 2 ≤ 1) :
    let D := sixHarmonics u x
    let P := fun (k : ℕ) i => harmonicProj 6 k (fun ξ => ⟪u ξ, f i⟫)
    let N := fun j => Real.sqrt 63 * ∑ i, ∑ h, b i h *
      ⟪sphereMul 6 (e h) (sphereMul 6 (e i) (P j i)), P (j + 2) h⟫
    let F := fun j : ℕ => (4 * (j : ℝ) + 14) * |N j| / (18 * D.t)
    (∑' i : ℕ, F (2 * i + 3)) ≤ Real.sqrt (14 / 1755 * D.rOdd * D.R₀) := by
  intro D P N F
  refine self_rotation_odd hu ht (x := x) (F := F) ?_
  intro j hj
  have hj' : (3 : ℝ) ≤ j := by exact_mod_cast hj
  have hc := (self_rotation_coeff hj').1
  have hq (k : ℕ) : 0 ≤ D.q k := by
    change 0 ≤ if k = 1 then 0 else degreeMass u k / (linkEnergy u - 6)
    split
    · exact le_rfl
    · exact div_nonneg ((degreeMass_sums hu).2.2.2.2 _) (sub_pos.mpr ht).le
  have hlam : 0 ≤ sphericalEigenvalue 6 (j + 2) - 24 := by
    unfold sphericalEigenvalue
    push_cast
    nlinarith only [hj']
  refine (self_rotation_ne_one hu ht x e f hb hb' hj).trans ?_
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (hq j)) hlam) (hq (j + 2))
  have hlam' : sphericalEigenvalue 6 j = (j : ℝ) * (j + 5) := by
    unfold sphericalEigenvalue
    push_cast
    ring
  rw [← hlam'] at h
  exact h

end HarmonicMap
