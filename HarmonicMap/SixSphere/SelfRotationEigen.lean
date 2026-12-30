module

public import HarmonicMap.Sphere.DirStep
import HarmonicMap.Analysis.LadderNorms

/-!
# Eigenvalues of lowering followed by raising

III.1.18, `main.tex` lines 8707–8734. Lower an eigenvector in the
chosen direction. When the result is nonzero, the polarized ladder
identity shifts the scaled eigenvalue by 2k + 3. Thus the integer
parameter in the slice calculation is obtained without a choice
of transverse spherical coordinates.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Transpose a directional step between two prescribed degrees. -/
theorem self_rotation_adjoint {m n : ℕ} (a : 𝔼) {φ ψ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 6 n) (hψ : ψ ∈ sphericalHarmonic 6 m) :
    ⟪dirStep 6 m a φ, ψ⟫ = ⟪φ, dirStep 6 n a ψ⟫ := by
  rw [inner_dirStep_left m a φ hψ, real_inner_comm (dirStep 6 n a ψ) φ,
    inner_dirStep_left n a ψ hφ, ← sphereMul_symm, real_inner_comm]

private theorem rotation_polar {l : ℕ} {a : 𝔼} (ha : ‖a‖ = 1) {w v : 𝓛}
    (hw : w ∈ sphericalHarmonic 6 (l + 1)) (hv : v ∈ sphericalHarmonic 6 (l + 1)) :
    (2 * (l : ℝ) + 9) * ⟪dirStep 6 (l + 2) a w, dirStep 6 (l + 2) a v⟫ =
      ⟪w, v⟫ + (2 * (l : ℝ) + 5) * ⟪dirStep 6 l a w, dirStep 6 l a v⟫ := by
  have hnorm {z : 𝓛} (hz : z ∈ sphericalHarmonic 6 (l + 1)) :=
    (sphere_harmonicLadder ha).identity6 hz (dirStep_mem (l + 2) a z)
      (dirStep_mem l a z) (sphereMul_eq_dirStep_add a hz).1
  have h := hnorm ((sphericalHarmonic 6 (l + 1)).add_mem hw hv)
  simp only [map_add, norm_add_sq_real] at h
  linear_combination (1 / 2 : ℝ) * (h - hnorm hw - hnorm hv)

private theorem rotation_lower {l : ℕ} {a : 𝔼} (ha : ‖a‖ = 1) {φ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 6 (l + 2)) {r : ℝ}
    (he : ((2 * (l : ℝ) + 9) * (2 * l + 7)) •
      dirStep 6 (l + 2) a (dirStep 6 (l + 1) a φ) = r • φ) :
    let w := dirStep 6 (l + 1) a φ
    ((2 * (l : ℝ) + 7) * (2 * l + 5)) • dirStep 6 (l + 1) a (dirStep 6 l a w) =
      (r - (2 * l + 7)) • w := by
  intro w
  have hw : w ∈ sphericalHarmonic 6 (l + 1) := dirStep_mem _ _ _
  let x := ((2 * (l : ℝ) + 7) * (2 * l + 5)) • dirStep 6 (l + 1) a (dirStep 6 l a w)
  let y := (r - (2 * (l : ℝ) + 7)) • w
  have h (v : 𝓛) (hv : v ∈ sphericalHarmonic 6 (l + 1)) : ⟪x, v⟫ = ⟪y, v⟫ := by
    have h₁ := congrArg (fun p : 𝓛 => ⟪p, dirStep 6 (l + 2) a v⟫) he
    simp only [real_inner_smul_left] at h₁
    rw [← self_rotation_adjoint a hφ hv] at h₁
    unfold x y
    rw [real_inner_smul_left, real_inner_smul_left, self_rotation_adjoint a (dirStep_mem l a _) hv]
    linear_combination h₁ - (2 * (l : ℝ) + 7) * rotation_polar ha hw hv
  have hh := h (x - y) (Submodule.sub_mem _ (Submodule.smul_mem _ _ (dirStep_mem _ _ _))
    (Submodule.smul_mem _ _ hw))
  change x = y
  have hh' : ⟪x - y, x - y⟫ = 0 := by rw [inner_sub_left, hh, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hh')

/-- Scaled eigenvalues on degree `l+1` have the form k(k+4) − m(m+4), k = l+1. -/
theorem self_rotation_eigen {l : ℕ} {a : 𝔼} (ha : ‖a‖ = 1) {φ : 𝓛}
    (hφ : φ ∈ sphericalHarmonic 6 (l + 1)) (hne : φ ≠ 0) {r : ℝ}
    (he : ((2 * (l : ℝ) + 7) * (2 * l + 5)) •
      dirStep 6 (l + 1) a (dirStep 6 l a φ) = r • φ) :
    ∃ m : ℕ, m ≤ l + 1 ∧ r = ((l : ℝ) + 1) * (l + 5) - (m : ℝ) * (m + 4) := by
  induction l generalizing φ r with
  | zero =>
    let w := dirStep 6 0 a φ
    have hw : w ∈ sphericalHarmonic 6 0 := dirStep_mem _ _ _
    by_cases h : w = 0
    · unfold w at h
      rw [h, map_zero, smul_zero, eq_comm] at he
      refine ⟨1, by decide, ?_⟩
      rw [(smul_eq_zero.mp he).resolve_right hne]
      norm_num
    have hpos := pow_pos (norm_pos_iff.mpr h) 2
    have hh := congrArg (fun p : 𝓛 => ⟪p, dirStep 6 1 a w⟫) he
    change ⟪((2 * ((0 : ℕ) : ℝ) + 7) * (2 * ((0 : ℕ) : ℝ) + 5)) •
      dirStep 6 1 a w, dirStep 6 1 a w⟫ = ⟪r • φ, dirStep 6 1 a w⟫ at hh
    rw [real_inner_smul_left, real_inner_smul_left, ← self_rotation_adjoint a hφ hw,
      real_inner_self_eq_norm_sq] at hh
    change _ = r * ⟪w, w⟫ at hh
    rw [real_inner_self_eq_norm_sq] at hh
    obtain ⟨h₁, h₂⟩ := sphereMul_zero_dirStep a a hw hw
    rw [h₁, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ha,
      real_inner_self_eq_norm_sq] at h₂
    refine ⟨0, by decide, ?_⟩
    apply mul_right_cancel₀ hpos.ne'
    push_cast at hh h₂ ⊢
    linarith only [hh, h₂]
  | succ l ih =>
    by_cases h : dirStep 6 (l + 1) a φ = 0
    · rw [h, map_zero, smul_zero, eq_comm] at he
      refine ⟨l + 2, le_rfl, ?_⟩
      rw [(smul_eq_zero.mp he).resolve_right hne]
      push_cast
      ring
    have he' := rotation_lower (l := l) ha hφ (r := r) (by
      push_cast at he
      ring_nf at he ⊢
      exact he)
    obtain ⟨m, hm, hr⟩ := ih (dirStep_mem _ _ _) h he'
    refine ⟨m, by omega, ?_⟩
    push_cast
    linarith only [hr]

end HarmonicMap
