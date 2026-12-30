module

public import HarmonicMap.SixSphere.SelfCylBlocks
import HarmonicMap.SixSphere.SelfCylPreserve
import HarmonicMap.SixSphere.SelfCylProfileMul
import HarmonicMap.Sphere.DirStep

/-!
# The top angular component of round degree five

III.3B.3 and III.5B.2 of `main.tex`, (RE12). Multiplication by height
preserves angular degree five. The round degree-four part of the
product is therefore orthogonal to the product itself.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "𝓗" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem hb_top_orthogonal {e : OrthonormalBasis (Fin 7) ℝ 𝔼}
    {φ ψ : 𝓛} {U : ℝ → 𝓗} (hu : selfCylProfile e φ U)
    (hi : ∀ z ∈ Icc (-1 : ℝ) 1, U z ∈ sphericalHarmonic 5 5)
    (hψ : ψ ∈ sphericalHarmonic 6 4) : ⟪φ, ψ⟫ = 0 := by
  obtain ⟨W, hw, hW⟩ := self_cyl_restrict e hψ
  have hfix : selfCylProfile e φ (fun z => (sphericalHarmonic 5 5).starProjection (U z)) :=
    self_cyl_congr hu fun z hz => Submodule.starProjection_eq_self_iff.mpr (hi z hz)
  have hzero : selfCylProfile e 0
      (fun z => (sphericalHarmonic 5 5).starProjection (W z)) := by
    rw [(self_cyl_project 5 hw).2 (by decide)]
    exact self_cyl_profile_zero e
  exact (self_cyl_adjoint 5 hu hW hfix hzero).trans (inner_zero_right _)

/-- A pure fifth angular mode lies in the kernel of axial lowering. -/
theorem self_hb_top_five (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {φ : 𝓛} {U : ℝ → 𝓗}
    (hp : φ ∈ sphericalHarmonic 6 5) (hu : selfCylProfile e φ U)
    (hi : ∀ z ∈ Icc (-1 : ℝ) 1, U z ∈ sphericalHarmonic 5 5) :
    dirStep 6 4 (e (Fin.last 6)) φ = 0 := by
  let a := e (Fin.last 6)
  let ψ := dirStep 6 4 a φ
  have hψ : ψ ∈ sphericalHarmonic 6 4 := dirStep_mem (d := 6) 4 a φ
  have h : ⟪sphereMul 6 a φ, ψ⟫ = 0 :=
    hb_top_orthogonal (self_cyl_profile_last hu) (fun z hz =>
      (sphericalHarmonic 5 5).smul_mem z (hi z hz)) hψ
  have ho : ⟪dirStep 6 6 a φ, ψ⟫ = 0 :=
    sphericalHarmonic_orthogonalFamily 6 (show 6 ≠ 4 by decide)
      ⟨_, dirStep_mem (d := 6) 6 a φ⟩ ⟨ψ, hψ⟩
  rw [(sphereMul_eq_dirStep_add (l := 4) (d := 6) a hp).1, inner_add_left, ho, zero_add] at h
  exact (inner_self_eq_zero (𝕜 := ℝ)).mp h

end HarmonicMap
