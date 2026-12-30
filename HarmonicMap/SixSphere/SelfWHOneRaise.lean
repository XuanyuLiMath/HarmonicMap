module

public import HarmonicMap.SixSphere.SelfWHOneTail
public import HarmonicMap.SixSphere.SelfWHRaise
import HarmonicMap.Analysis.LadderNorms
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Height steps orthogonal to the zonal harmonics

III.4F.1, (WH4) of `main.tex`, lines 15622–15656. Lowering
preserves orthogonality to the zonal family. The ladder identity
then starts with zero in degree zero, giving the angular-degree-one
bound on the entire nonzonal subspace.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem wh_one_raise_coeff (j : ℕ) :
    (2 * (j : ℝ) + 9) * selfWHOneStepSq (j + 1) =
      1 + (2 * (j : ℝ) + 5) * selfWHOneStepSq j := by
  unfold selfWHOneStepSq
  rw [Nat.cast_succ, show 2 * ((j : ℝ) + 1) + 5 = 2 * j + 7 by ring,
    show 2 * ((j : ℝ) + 1) + 7 = 2 * j + 9 by ring]
  field_simp
  ring

private theorem wh_one_lower_of_raise {a : 𝔼} {P : ℕ → 𝓛} {j : ℕ} {φ : 𝓛}
    (hp : P j ∈ sphericalHarmonic 6 j)
    (hu : dirStep 6 (j + 1) a (P j) = selfZonalC j • P (j + 1))
    (hφ : φ ∈ sphericalHarmonic 6 (j + 1)) (ho : ⟪φ, P (j + 1)⟫ = 0)
    (hr : ∀ ψ ∈ sphericalHarmonic 6 j, ⟪ψ, P j⟫ = 0 →
      ‖dirStep 6 (j + 1) a ψ‖ ^ 2 ≤ selfWHOneStepSq j * ‖ψ‖ ^ 2) :
    ‖dirStep 6 j a φ‖ ^ 2 ≤ selfWHOneStepSq j * ‖φ‖ ^ 2 := by
  have hq := dirStep_mem j a φ
  have hz : ⟪dirStep 6 j a φ, P j⟫ = 0 := by
    rw [inner_dirStep_left _ _ _ hp, ← sphereMul_symm, real_inner_comm,
      ← inner_dirStep_left _ _ _ hφ, hu, real_inner_smul_left, real_inner_comm, ho, mul_zero]
  have hc : 0 ≤ selfWHOneStepSq j := (sq_nonneg _).trans_eq (self_wh_one_step j).2.1
  refine HarmonicLadder.sq_le_of_adjoint hc ?_ (hr _ hq hz)
  rw [← real_inner_self_eq_norm_sq, inner_dirStep_left _ _ _ hq, ← sphereMul_symm,
    real_inner_comm, ← inner_dirStep_left _ _ _ hφ, real_inner_comm]
  exact real_inner_le_norm _ _

/-- The angular-degree-one coefficient bounds raising on the nonzonal subspace. -/
theorem self_wh_one_raise {a : 𝔼} (ha : ‖a‖ = 1) (P : ℕ → 𝓛)
    (h₀ : sphericalHarmonic 6 0 = Submodule.span ℝ {P 0})
    (hp : ∀ j, P j ∈ sphericalHarmonic 6 j)
    (hu : ∀ j, dirStep 6 (j + 1) a (P j) = selfZonalC j • P (j + 1))
    (j : ℕ) {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 j) (ho : ⟪φ, P j⟫ = 0) :
    ‖dirStep 6 (j + 1) a φ‖ ^ 2 ≤ selfWHOneStepSq j * ‖φ‖ ^ 2 := by
  induction j generalizing φ with
  | zero =>
    rw [h₀] at hφ
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hφ
    have h : ⟪c • P 0, c • P 0⟫ = 0 := by rw [real_inner_smul_right, ho, mul_zero]
    simp [inner_self_eq_zero.mp h]
  | succ j ih =>
    have hd := wh_one_lower_of_raise (hp j) (hu j) hφ ho (fun _ h => ih h)
    have h := (sphere_harmonicLadder ha).identity6 (l := j) hφ (dirStep_mem (j + 2) a φ)
      (dirStep_mem j a φ) (sphereMul_eq_dirStep_add (l := j) a hφ).1
    change ‖dirStep 6 (j + 2) a φ‖ ^ 2 ≤ selfWHOneStepSq (j + 1) * ‖φ‖ ^ 2
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * (j : ℝ) + 9)
    rw [h, ← mul_assoc, wh_one_raise_coeff]
    linarith only [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2 * (j : ℝ) + 5)]

/-- The same coefficient bounds lowering from the next nonzonal subspace. -/
theorem self_wh_one_lower {a : 𝔼} (ha : ‖a‖ = 1) (P : ℕ → 𝓛)
    (h₀ : sphericalHarmonic 6 0 = Submodule.span ℝ {P 0})
    (hp : ∀ j, P j ∈ sphericalHarmonic 6 j)
    (hu : ∀ j, dirStep 6 (j + 1) a (P j) = selfZonalC j • P (j + 1))
    (j : ℕ) {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 (j + 1)) (ho : ⟪φ, P (j + 1)⟫ = 0) :
    ‖dirStep 6 j a φ‖ ^ 2 ≤ selfWHOneStepSq j * ‖φ‖ ^ 2 :=
  wh_one_lower_of_raise (hp j) (hu j) hφ ho fun _ h => self_wh_one_raise ha P h₀ hp hu j h

end HarmonicMap
