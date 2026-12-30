module

public import HarmonicMap.Defs.SelfMomentPair
public import HarmonicMap.SixSphere.SelfMomentSevenLift
public import HarmonicMap.SixSphere.SelfMomentElevenCoeff
import HarmonicMap.Sphere.QuadraticMoment
import Mathlib.Tactic.Ring

/-!
# Projection of the strong zonal quadratic to the cubic

III.3E.6, `main.tex` lines 13469–13484. The degree-one remainder
of each lift is orthogonal to the cubic test. The resulting matrix
uses the contracted b, with a single β multiplying the pairing.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

/-- Coefficients of the cubic linear term on the normalized strong profiles. -/
theorem self_moment_eleven_projection (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (b t d : Fin 6 → ℝ) (β : ℝ) (Z W : Fin 7 → 𝓛)
    (hZ : ∀ j : Fin 6, ⇑(Z j.castSucc) =ᵐ[μ] fun ξ =>
      21 / 8 * b j * (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 7))
    (hz : Z (Fin.last 6) = 0)
    (hW : ∀ j, W j ∈ sphericalHarmonic 6 3) (U : Fin 6 → 𝓛)
    (hu : ∀ i, ⇑(U i) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9)) :
    let x := fun i => β * b i
    let p := ∑ i, t i * x i
    let q := fun i => 8 * t i + 9 * d i
    let G := fun r i => (if r = i then -10 * p else 0) + 10 * t r * x i + x r * q i
    let c := 7 * Real.sqrt (32 / 2079) / 16 * Real.sqrt 6
    β * selfMomentPair e (-10) 9 t d Z W =
      c * ∑ r : Fin 6, ∑ i, G r i * ⟪U i, W r.castSucc⟫ := by
  intro x p q G c
  let w := fun r i : Fin 6 => ⟪U i, W r.castSucc⟫
  have h (i j k : Fin 6) :
      ⟪sphereMul 6 (e i.castSucc) (Z j.castSucc), W k.castSucc⟫ = c * b j * w k i := by
    obtain ⟨L, hL, hl, -⟩ := exists_linear_mem (d := 6) (e i.castSucc)
    have ho : ⟪L, W k.castSucc⟫ = (0 : ℝ) :=
      sphericalHarmonic_orthogonalFamily 6 (by decide : 1 ≠ 3) ⟨_, hL⟩ ⟨_, hW k.castSucc⟩
    rw [self_moment_seven_lift e i (hZ j) hl (hu i), inner_sub_left, real_inner_smul_left,
      real_inner_smul_left, ho, mul_zero, sub_zero]
    unfold c w
    ring
  refine Eq.trans ?_ (self_moment_eleven_coeff t q b w c β)
  simp only [selfMomentPair, Fin.sum_univ_castSucc (n := 6), hz, map_zero, inner_zero_left,
    add_zero, h, q]

end HarmonicMap
