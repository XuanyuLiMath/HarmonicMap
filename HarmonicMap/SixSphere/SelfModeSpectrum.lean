module

public import HarmonicMap.SixSphere.SelfModeRotation
import HarmonicMap.SixSphere.SelfModeProjection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Rotation eigenvalues on the angular harmonic decomposition

III.2C.1, `main.tex` lines 11214–11248. Work with arbitrary scalar
amplitudes, so the action also applies after normalizing the embeddings.
-/

open MeasureTheory Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)



private theorem project_away {l m : ℕ} (hne : l ≠ m) {x : 𝓛}
    (hx : x ∈ sphericalHarmonic 5 m) :
    (sphericalHarmonic 5 l).starProjection x = 0 := by
  have ho := (sphere_harmonicLadder (d := 5)
    (e := EuclideanSpace.single (0 : Fin 6) 1) (by simp)).orthogonal
  have h : x ∈ (sphericalHarmonic 5 l)ᗮ :=
    (Submodule.mem_orthogonal _ _).mpr fun y hy => ho l m hne y hy x hx
  exact Submodule.eq_starProjection_of_mem_orthogonal (Submodule.zero_mem _) (by simpa using h)

private theorem projected_contraction {i : ℕ} {b : Fin 6 → 𝓛} {p q : 𝓛}
    (hp : p ∈ sphericalHarmonic 5 (i + 2)) (hq : q ∈ sphericalHarmonic 5 i)
    (h : (∑ k, sphereMul 5 (EuclideanSpace.single k 1) (b k)) = p + q) :
    (∑ k, degreeStep 5 (i + 2) k (b k)) = p ∧ (∑ k, degreeStep 5 i k (b k)) = q := by
  constructor
  · have ha := congrArg (sphericalHarmonic 5 (i + 2)).starProjection h
    simp only [map_sum, map_add, Submodule.starProjection_eq_self_iff.mpr hp,
      project_away (by omega : i + 2 ≠ i) hq, add_zero] at ha
    exact ha
  · have ha := congrArg (sphericalHarmonic 5 i).starProjection h
    simp only [map_sum, map_add, Submodule.starProjection_eq_self_iff.mpr hq,
      project_away (by omega : i ≠ i + 2) hp, zero_add] at ha
    exact ha

private theorem rotation_algebra (i : ℕ) (x y z : 𝓛) :
    let u := (((i + 1 : ℕ) : ℝ) + 1) / (2 * ((i + 1 : ℕ) : ℝ) + 6)
    let v := ((i : ℝ) + 4) / (2 * i + 4)
    x + y + z + (2 * (i : ℝ) + 4) • v • y - (2 * (i : ℝ) + 8) • u • x =
      (-((i : ℝ) + 1)) • x + ((i : ℝ) + 5) • y + z := by
  intro u v
  have hu : (2 * (i : ℝ) + 8) * u = i + 2 := by
    unfold u
    push_cast
    field_simp
    ring
  have hv : (2 * (i : ℝ) + 4) * v = i + 4 := by
    unfold v
    field_simp
  rw [smul_smul, smul_smul, hu, hv]
  module

/-- At positive degree the eigenvalues on the two images and their complement are
`-(i+1)`, `i+5` and `1`, respectively. Either of the images may have zero amplitude. -/
theorem self_mode_spectrum (i : ℕ) {B : 𝔽 → 𝔽} (hB : ContDiffOn ℝ ∞ (homExt B) {0}ᶜ)
    {φ ψ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 (i + 2)) (hψ : ψ ∈ sphericalHarmonic 5 i)
    {N : Fin 6 → 𝓛} (hN : (∑ k, sphereMul 5 (EuclideanSpace.single k 1) (N k)) = 0)
    (hb : ∀ k, harmonicProj 5 (i + 1) (fun η => B η k) =
      degreeStep 5 (i + 1) k φ + degreeStep 5 (i + 1) k ψ + N k) (a : Fin 6) :
    harmonicProj 5 (i + 1) (fun η => currentOperator B η a) =
      (-((i : ℝ) + 1)) • degreeStep 5 (i + 1) a φ +
        ((i : ℝ) + 5) • degreeStep 5 (i + 1) a ψ + N a := by
  let b := fun k => harmonicProj 5 (i + 1) fun η => B η k
  let u := (((i + 1 : ℕ) : ℝ) + 1) / (2 * ((i + 1 : ℕ) : ℝ) + 6)
  let v := ((i : ℝ) + 4) / (2 * i + 4)
  have he : (∑ k, sphereMul 5 (EuclideanSpace.single k 1) (b k)) = u • φ + v • ψ := by
    simp only [b, hb, map_add, sum_add_distrib, hN, add_zero, self_mode_raising (i + 1) hφ,
      self_mode_lowering i hψ, u, v]
  obtain ⟨hp, hq⟩ := projected_contraction (Submodule.smul_mem _ _ hφ)
    (Submodule.smul_mem _ _ hψ) he
  unfold b at hp hq
  have r := self_mode_rotation i hB a
  dsimp only at r
  simp only [hp, hq, map_smul] at r
  refine r.trans ?_
  rw [hb a]
  exact rotation_algebra i _ _ _

end HarmonicMap
