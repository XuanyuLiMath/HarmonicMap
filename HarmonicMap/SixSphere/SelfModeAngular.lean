module

public import HarmonicMap.Sphere.CurrentOperator
import Mathlib.Tactic.Ring

/-!
# Action of a single angular derivative on a harmonic

III.2C.1, `main.tex` lines 11214–11248. Polarizing the ladder identity
expresses each infinitesimal rotation as a difference of compositions
through the two neighbouring scalar degrees and a diagonal term.
-/

open MeasureTheory Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem step_dual {i j : ℕ} (a : Fin 6) {φ ψ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 5 i) (hψ : ψ ∈ sphericalHarmonic 5 j) :
    ⟪φ, degreeStep 5 i a ψ⟫ = ⟪degreeStep 5 j a φ, ψ⟫ := by
  rw [inner_degreeStep_left a φ hψ, real_inner_comm _ φ, inner_degreeStep_left a ψ hφ,
    real_inner_comm _ ψ, sphereMul_symm]

private theorem rotation_coefficients (i : ℕ) (t u v : ℝ) :
    t + (2 * (i : ℝ) + (5 : ℕ) - 1) * u - (2 * (i : ℝ) + (5 : ℕ) + 3) * v =
      t + (2 * (i : ℝ) + 4) * u - (2 * (i : ℝ) + 8) * v := by
  push_cast
  ring

private theorem rotated_step (i : ℕ) (a k : Fin 6) {φ x : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 5 (i + 1)) (hx : x ∈ sphericalHarmonic 5 (i + 1)) :
    (2 * (i : ℝ) + (5 : ℕ) + 1) * (⟪degreeStep 5 i a φ, degreeStep 5 i k x⟫ -
      ⟪degreeStep 5 i k φ, degreeStep 5 i a x⟫) =
      (if a = k then ⟪φ, x⟫ else 0) +
        (2 * (i : ℝ) + 4) * ⟪degreeStep 5 i a φ, degreeStep 5 i k x⟫ -
        (2 * (i : ℝ) + 8) * ⟪degreeStep 5 (i + 2) a φ, degreeStep 5 (i + 2) k x⟫ := by
  exact (inner_degreeStep_sub i a k hφ hx).trans (rotation_coefficients i _ _ _)

private theorem rotated_pair (i : ℕ) (a k : Fin 6) {g : 𝔽 → ℝ}
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 (i + 1)) :
    let x := harmonicProj 5 (i + 1) fun η => g η
    ⟪φ, harmonicProj 5 (i + 1) (fun η => angularDeriv a k g η)⟫ =
      (if a = k then ⟪φ, x⟫ else 0) +
        (2 * (i : ℝ) + 4) * ⟪degreeStep 5 i a φ, degreeStep 5 i k x⟫ -
        (2 * (i : ℝ) + 8) * ⟪degreeStep 5 (i + 2) a φ, degreeStep 5 (i + 2) k x⟫ := by
  intro x
  have hx : x ∈ sphericalHarmonic 5 (i + 1) := harmonicProj_mem _ _ _
  obtain ⟨P, _, _, hP⟩ := exists_harmonicPoly_of_mem hφ
  let f := fun w : 𝔽 => MvPolynomial.eval (fun k => w k) P
  have hf : harmonicProj 5 (i + 1) (fun η => f η) = φ := by
    rw [harmonicProj_of_ae_eq hP.symm, Submodule.starProjection_eq_self_iff.mpr hφ]
  have h := inner_harmonicProj_angularDeriv i a k (f := f) hg
  rw [hf] at h
  exact h.trans (rotated_step i a k hφ hx)

/-- The projected rotation on one scalar entry, at any positive degree. -/
theorem self_mode_angular (i : ℕ) (a k : Fin 6) {g : 𝔽 → ℝ}
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    let x := harmonicProj 5 (i + 1) fun η => g η
    harmonicProj 5 (i + 1) (fun η => angularDeriv a k g η) =
      (if a = k then x else 0) +
        (2 * (i : ℝ) + 4) • degreeStep 5 (i + 1) a (degreeStep 5 i k x) -
        (2 * (i : ℝ) + 8) • degreeStep 5 (i + 1) a (degreeStep 5 (i + 2) k x) := by
  intro x
  let y := harmonicProj 5 (i + 1) (fun η => angularDeriv a k g η)
  let z := (if a = k then x else 0) +
    (2 * (i : ℝ) + 4) • degreeStep 5 (i + 1) a (degreeStep 5 i k x) -
    (2 * (i : ℝ) + 8) • degreeStep 5 (i + 1) a (degreeStep 5 (i + 2) k x)
  have hx : x ∈ sphericalHarmonic 5 (i + 1) := harmonicProj_mem _ _ _
  have hz : z ∈ sphericalHarmonic 5 (i + 1) := by
    exact Submodule.sub_mem _ (Submodule.add_mem _ (by split <;> simp [hx])
      (Submodule.smul_mem _ _ (degreeStep_mem _ _ _)))
      (Submodule.smul_mem _ _ (degreeStep_mem _ _ _))
  have ht (φ : 𝓛) (hφ : φ ∈ sphericalHarmonic 5 (i + 1)) : ⟪φ, y⟫ = ⟪φ, z⟫ := by
    have h := rotated_pair i a k hg hφ
    unfold z
    rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      step_dual a hφ (degreeStep_mem _ _ _), step_dual a hφ (degreeStep_mem _ _ _)]
    split <;> rename_i he <;> simpa only [y, x, he, ↓reduceIte, inner_zero_right] using h
  have hy : y ∈ sphericalHarmonic 5 (i + 1) := harmonicProj_mem _ _ _
  change y = z
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_right, ht _ (Submodule.sub_mem _ hy hz), sub_self]

end HarmonicMap
