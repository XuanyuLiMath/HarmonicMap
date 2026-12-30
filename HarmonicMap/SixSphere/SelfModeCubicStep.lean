module

public import HarmonicMap.SixSphere.SelfMultiplierProjection
import HarmonicMap.Sphere.DirStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The cubic test is the normalized lowering embedding

III.2C.1, `main.tex` lines 11249–11275. The angular degree-three
step of a quadratic retains exactly the part left after subtracting
the linear projection. Here the factor v₃ is √3 / 2.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace Matrix

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The normalized cubic field is the lower embedding of the matrix coordinate. -/
theorem self_mode_cubic_step (T : 𝕄) (hs : Tᵀ = T) (ht : T.trace = 0)
    {φ : 𝓛} (he : ⇑φ =ᵐ[σ] fun η => Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫)
    (k : Fin 6) :
    let L := Matrix.toEuclideanLin T
    let H := fun w : 𝔽 => (Real.sqrt 3)⁻¹ •
      ((2 * Real.sqrt 24 * ⟪w, L w⟫) • w - (Real.sqrt 6 * ‖w‖ ^ 2) • L w)
    ⇑((Real.sqrt 3 / 2)⁻¹ • degreeStep 5 3 k φ) =ᵐ[σ] fun η => H η k := by
  intro L H
  let f := harmonicProj 5 2 (fun η : 𝕋 => ⟪(η : 𝔽), L η⟫)
  have hf : f ∈ sphericalHarmonic 5 2 := harmonicProj_mem _ _ _
  obtain ⟨hf', hd⟩ := self_multiplier_projection T hs ht
  have hφ : φ = Real.sqrt 24 • f := by
    apply Lp.ext
    filter_upwards [he, Lp.coeFn_smul (Real.sqrt 24) f, hf'] with η h₁ h₂ h₃
    rw [h₁, h₂, Pi.smul_apply, smul_eq_mul]
    exact congrArg (Real.sqrt 24 * ·) h₃.symm
  let e : 𝔽 := EuclideanSpace.single k 1
  have hu : degreeStep 5 3 k f = sphereMul 5 e f - dirStep 5 1 e f :=
    eq_sub_of_add_eq (sphereMul_eq_dirStep_add (l := 1) e hf).1.symm
  have hr : Real.sqrt 24 = 2 * Real.sqrt 6 := by
    rw [show (24 : ℝ) = 2 ^ 2 * 6 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  let c := (Real.sqrt 3 / 2)⁻¹ * Real.sqrt 24
  rw [hφ, map_smul, smul_smul, hu]
  filter_upwards [Lp.coeFn_smul c (sphereMul 5 e f - dirStep 5 1 e f),
    Lp.coeFn_sub (sphereMul 5 e f) (dirStep 5 1 e f), coeFn_sphereMul 5 e f, hd e, hf']
    with η h₁ h₂ h₃ h₄ h₅
  change f η = ⟪(η : 𝔽), L η⟫ at h₅
  change dirStep 5 1 e f η = ⟪e, L η⟫ / 4 at h₄
  rw [h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃, h₅, h₄]
  simp only [H, c, e, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_left,
    conj_trivial, one_mul, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    mem_sphere_zero_iff_norm.mp η.2, hr, inv_div]
  ring

end HarmonicMap
