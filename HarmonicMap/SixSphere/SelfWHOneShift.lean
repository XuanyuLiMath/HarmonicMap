module

public import HarmonicMap.SixSphere.SelfWHOnePerp
import HarmonicMap.SixSphere.SelfCylPreserve
import HarmonicMap.SixSphere.SelfCylProfileMul
import HarmonicMap.SixSphere.ExteriorTail

/-!
# The height shift on angular degree one

III.4F.1, (WH4) of `main.tex`, lines 15620–15656. The axial
multiplier preserves angular degree one. Pairing against the
projected output therefore keeps only that angular degree
in each of the two neighboring round harmonics.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "𝓗" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- Bound the degree-one angular component after multiplication by height. -/
theorem self_wh_one_shift {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {φ : 𝓛}
    {p q : ℕ → 𝓛} {W U : ℕ → ℝ → 𝓗}
    (hW : ∀ j, selfCylProfile e ((sphericalHarmonic 6 j).starProjection φ) (W j))
    (hp : ∀ j, p j ∈ sphericalHarmonic 6 j)
    (hw : ∀ j, selfCylProfile e (p j) (fun t => (sphericalHarmonic 5 1).starProjection (W j t)))
    (hU : ∀ j, selfCylProfile e ((sphericalHarmonic 6 j).starProjection
      (sphereMul 6 (e (Fin.last 6)) φ)) (U j))
    (hq : ∀ j, q j ∈ sphericalHarmonic 6 j)
    (hu : ∀ j, selfCylProfile e (q j) (fun t => (sphericalHarmonic 5 1).starProjection (U j t))) :
    ∀ j : ℕ, ‖q (j + 1)‖ ≤ selfWHOneStep j * ‖p j‖ + selfWHOneStep (j + 1) * ‖p (j + 2)‖ := by
  intro j
  let a := e (Fin.last 6)
  let K := sphericalHarmonic 5 1
  have hid (w : 𝓗) : K.starProjection (K.starProjection w) = K.starProjection w :=
    Submodule.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem w)
  have hfix : selfCylProfile e (q (j + 1))
      (fun t => K.starProjection (K.starProjection (U (j + 1) t))) := by
    simp only [hid]
    exact hu _
  have hmul : selfCylProfile e (sphereMul 6 a (q (j + 1)))
      (fun t => K.starProjection (t • K.starProjection (U (j + 1) t))) := by
    simp only [map_smul, hid]
    exact self_cyl_profile_last (hu _)
  have hpair : ⟪q (j + 1), q (j + 1)⟫ = ⟪dirStep 6 (j + 1) a φ, q (j + 1)⟫ :=
    self_cyl_adjoint 1 (hU _) (hu _) (hu _) hfix
  have hinner (i : ℕ) :
      ⟪dirStep 6 (j + 1) a ((sphericalHarmonic 6 i).starProjection φ), q (j + 1)⟫ =
        ⟪dirStep 6 (j + 1) a (p i), q (j + 1)⟫ := by
    rw [inner_dirStep_left _ _ _ (hq _), inner_dirStep_left _ _ _ (hq _)]
    exact (self_cyl_adjoint 1 (hW i) (self_cyl_profile_last (hu (j + 1))) (hw i) hmul).symm
  rw [real_inner_self_eq_norm_sq, dirStep_eq_neighbours j a φ, inner_add_left,
    hinner j, hinner (j + 2), ← inner_add_left] at hpair
  have hr := (self_wh_one_steps (hp j) (hw j)).1
  have hl := (self_wh_one_steps (hp (j + 2)) (hw (j + 2))).2 (by omega)
  have hb := (norm_add_le _ _).trans (add_le_add hr hl)
  rcases (norm_nonneg (q (j + 1))).eq_or_lt with hz | hz
  · rw [← hz]
    exact (norm_nonneg _).trans hb
  · apply le_of_mul_le_mul_right _ hz
    rw [← sq, hpair]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hb hz.le)

end HarmonicMap
