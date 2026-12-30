module

public import HarmonicMap.Sphere.DirStep

/-!
# Splitting off new angular chains

III.2C.3, `main.tex` lines 11380–11408. The raising image is finite
dimensional. Its orthogonal complement in the next harmonic degree is
annihilated by the downward step in the same direction.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- Split a harmonic into a raised field and a field at the start of a chain. -/
theorem self_chain_split (a : 𝔽) (i : ℕ) {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 5 (i + 1)) :
    ∃ ψ ∈ sphericalHarmonic 5 i, ∃ z ∈ sphericalHarmonic 5 (i + 1),
      dirStep 5 i a z = 0 ∧ φ = dirStep 5 (i + 1) a ψ + z := by
  let K := (sphericalHarmonic 5 i).map (dirStep 5 (i + 1) a).toLinearMap
  obtain ⟨w, hw, ho⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := K) φ
  obtain ⟨ψ, hψ, he⟩ := Submodule.mem_map.mp hw
  change dirStep 5 (i + 1) a ψ = w at he
  subst w
  let z := φ - dirStep 5 (i + 1) a ψ
  have hz : z ∈ sphericalHarmonic 5 (i + 1) :=
    Submodule.sub_mem _ hφ (dirStep_mem _ _ _)
  refine ⟨ψ, hψ, z, hz, ?_, (add_sub_cancel _ _).symm⟩
  have hq := dirStep_mem i a z
  have hm : dirStep 5 (i + 1) a (dirStep 5 i a z) ∈ K :=
    Submodule.mem_map.mpr ⟨_, hq, rfl⟩
  have hzero : ⟪dirStep 5 (i + 1) a (dirStep 5 i a z), z⟫ = (0 : ℝ) :=
    (Submodule.mem_orthogonal K _).mp ho _ hm
  rw [inner_dirStep_left _ _ _ hz, ← sphereMul_symm, real_inner_comm,
    ← inner_dirStep_left _ _ _ hq] at hzero
  exact inner_self_eq_zero.mp hzero

end HarmonicMap
