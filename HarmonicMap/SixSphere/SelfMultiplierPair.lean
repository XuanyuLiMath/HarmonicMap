module

public import HarmonicMap.Sphere.DirStep
import HarmonicMap.Sphere.TensorStep

/-!
# Couplings of a quadratic angular multiplier

III.2C.2, `main.tex` lines 11284–11305. Splitting the two coordinate
multiplications across the pairing isolates the common intermediate degree.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem multiplier_pair_matrix (T : 𝕄) (x : 𝔽) (u v : ℝ) :
    ⟪x, Matrix.toEuclideanLin T x⟫ * u * v =
      ∑ a, ∑ b, T a b * ((x b * u) * (x a * v)) := by
  rw [PiLp.inner_apply, sum_mul, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [RCLike.inner_apply, conj_trivial]
  change ((∑ b, T a b * x b) * x a) * u * v = _
  rw [sum_mul, sum_mul, sum_mul]
  exact sum_congr rfl fun b _ => by ring

private theorem multiplier_pair_integral (T : 𝕄) (P Q : Fin 6 → 𝓛) :
    (∫ η : 𝕋, ∑ a, ∑ b, T a b * (P b η * Q a η) ∂σ) =
      ∑ a, ∑ b, T a b * ⟪P b, Q a⟫ := by
  have hi (a b : Fin 6) : Integrable (fun η : 𝕋 => T a b * (P b η * Q a η)) σ :=
    (integrable_coeFn_mul (P b) (Q a)).const_mul _
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hi a b]
  refine sum_congr rfl fun b _ => ?_
  rw [integral_const_mul]
  exact congrArg (T a b * ·)
    (inner_eq_integral_of_aeeq (P b) (Q a) Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl).symm

private theorem multiplier_pair_coordinates (T : 𝕄) (φ ψ : 𝓛) :
    (∫ η : 𝕋, ⟪η.val, Matrix.toEuclideanLin T η.val⟫ * φ η * ψ η ∂σ) =
      ∑ a, ∑ b, T a b * ⟪sphereMul 5 (EuclideanSpace.single b 1) φ,
        sphereMul 5 (EuclideanSpace.single a 1) ψ⟫ := by
  let X := fun k => sphereMul 5 (EuclideanSpace.single k 1)
  have hco (f : 𝓛) : ∀ᵐ η ∂σ, ∀ k, X k f η = η.val k * f η := by
    refine ae_all_iff.mpr fun k => ?_
    filter_upwards [coeFn_sphereMul 5 (EuclideanSpace.single k 1) f] with η hη
    simpa only [X, EuclideanSpace.inner_single_right, conj_trivial, one_mul] using hη
  refine Eq.trans ?_ (multiplier_pair_integral T (fun b => X b φ) (fun a => X a ψ))
  refine integral_congr_ae ?_
  filter_upwards [hco φ, hco ψ] with η hφ hψ
  simp only [hφ, hψ]
  exact multiplier_pair_matrix T η.val (φ η) (ψ η)

/-- The coupling across two degrees is a double raising projection. -/
theorem self_multiplier_pair (T : 𝕄) (i : ℕ) {φ ψ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 5 i) (hψ : ψ ∈ sphericalHarmonic 5 (i + 2)) :
    (∫ η : 𝕋, ⟪η.val, Matrix.toEuclideanLin T η.val⟫ * φ η * ψ η ∂σ) =
      ∑ a, ∑ b, T a b * ⟪degreeStep 5 (i + 2) a (degreeStep 5 (i + 1) b φ), ψ⟫ := by
  rw [multiplier_pair_coordinates]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => congrArg (T a b * ·) ?_
  rw [← inner_dirStep_cross _ _ hφ hψ, dirStep_single, dirStep_single,
    inner_degreeStep_left a _ hψ, real_inner_comm,
    inner_degreeStep_left a _ (degreeStep_mem (i + 1) b φ), real_inner_comm, sphereMul_symm]

/-- A gap of more than two degrees forces the quadratic pairing to vanish. -/
theorem self_multiplier_pair_gap (T : 𝕄) {i j : ℕ} {φ ψ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 5 i) (hψ : ψ ∈ sphericalHarmonic 5 j) (hgap : i + 2 < j) :
    (∫ η : 𝕋, ⟪η.val, Matrix.toEuclideanLin T η.val⟫ * φ η * ψ η ∂σ) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
  rw [multiplier_pair_coordinates]
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
  let A : 𝔽 := EuclideanSpace.single a 1
  let B : 𝔽 := EuclideanSpace.single b 1
  have ho := (sphere_harmonicLadder (e := B) (by simp [B])).orthogonal
  have hz (l : ℕ) (hl : i < l) {q : 𝓛} (hq : q ∈ sphericalHarmonic 5 (l + 1)) :
      ⟪sphereMul 5 B φ, q⟫ = 0 := by
    rw [sphereMul_symm, (sphereMul_eq_dirStep_add B hq).1, inner_add_right,
      ho i (l + 2) (by omega) _ hφ _ (dirStep_mem _ _ _),
      ho i l hl.ne _ hφ _ (dirStep_mem _ _ _), add_zero]
  change T a b * ⟪sphereMul 5 B φ, sphereMul 5 A ψ⟫ = 0
  rw [(sphereMul_eq_dirStep_add (l := m + 1) A hψ).1, inner_add_right,
    hz (m + 2) (by omega) (dirStep_mem _ _ _), hz m (by omega) (dirStep_mem _ _ _),
    add_zero, mul_zero]

/-- Multiplication by a quadratic also has no component at the next degree. -/
theorem self_multiplier_pair_one (T : 𝕄) (i : ℕ) {φ ψ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 5 i) (hψ : ψ ∈ sphericalHarmonic 5 (i + 1)) :
    (∫ η : 𝕋, ⟪η.val, Matrix.toEuclideanLin T η.val⟫ * φ η * ψ η ∂σ) = 0 := by
  rw [multiplier_pair_coordinates]
  refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => ?_
  let A : 𝔽 := EuclideanSpace.single a 1
  let B : 𝔽 := EuclideanSpace.single b 1
  have hb := sphere_harmonicLadder (e := B) (by simp [B])
  have ho := hb.orthogonal
  change T a b * ⟪sphereMul 5 B φ, sphereMul 5 A ψ⟫ = 0
  rw [(sphereMul_eq_dirStep_add A hψ).1, inner_add_right]
  cases i with
  | zero =>
    have hz := (hb.zero φ hφ).1
    rw [ho 1 2 (by decide) _ hz _ (dirStep_mem _ _ _),
      ho 1 0 (by decide) _ hz _ (dirStep_mem _ _ _), add_zero, mul_zero]
  | succ i =>
    rw [(sphereMul_eq_dirStep_add B hφ).1, inner_add_left, inner_add_left,
      ho (i + 2) (i + 3) (by omega) _ (dirStep_mem _ _ _) _ (dirStep_mem _ _ _),
      ho i (i + 3) (by omega) _ (dirStep_mem _ _ _) _ (dirStep_mem _ _ _),
      ho (i + 2) (i + 1) (by omega) _ (dirStep_mem _ _ _) _ (dirStep_mem _ _ _),
      ho i (i + 1) (by omega) _ (dirStep_mem _ _ _) _ (dirStep_mem _ _ _)]
    simp

end HarmonicMap
