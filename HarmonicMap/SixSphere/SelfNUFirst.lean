module

public import HarmonicMap.SixSphere.SelfNUAnglesR
public import HarmonicMap.SixSphere.SelfNUAnglesN
public import HarmonicMap.SixSphere.SelfNTJoin
public import HarmonicMap.SixSphere.SelfNUNorm

/-!
# The low matrix rows

III.7B.8 of `main.tex`. Use the angular bound with
the opposite input order when the test acts on the right.
-/

open MeasureTheory Metric Set Matrix
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

local notation "𝓡" => (ℝ × ℝ × ℝ)
local notation "𝓒" => (ℝ × ℝ × ℝ × ℝ)
local notation "𝓟" => (Fin 6 → Fin 6 → 𝕄)

/-- The symmetric test acting on the second argument. -/
theorem self_nu_inner_r (x y : 𝔽) :
    ‖selfNTRead selfNTUnitR (fun T => ⟪x, toEuclideanLin T y⟫)‖ ≤ 0.913 * ‖x‖ * ‖y‖ := by
  rw [show (fun T : 𝕄 => ⟪x, toEuclideanLin T y⟫) =
    (fun T => selfNTDirect T y x) from funext fun _ => real_inner_comm _ _]
  rw [mul_right_comm]
  exact self_nu_direct_r y x

/-- The skew test acting on the second argument. -/
theorem self_nu_inner_n (x y : 𝔽) :
    ‖selfNTRead selfNTUnitN (fun T => ⟪x, toEuclideanLin T y⟫)‖ ≤ 0.708 * ‖x‖ * ‖y‖ := by
  rw [show (fun T : 𝕄 => ⟪x, toEuclideanLin T y⟫) =
    (fun T => selfNTDirect T y x) from funext fun _ => real_inner_comm _ _]
  rw [mul_right_comm]
  exact self_nu_direct_n y x

/-- The three low terms in the symmetric projection. -/
theorem self_nu_low (a : 𝔼) (ha : ‖a‖ = 1) (b v : 𝔽)
    {F G H : ℝ → ℝ} {x y z : 𝓡} :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNLBound ν F x 2.64 → selfNLBound ν G y 2.4 → selfNLBound ν H z 0.54 →
    selfNTBound ν selfNTUnitR (fun t => selfNTLow b v (F t, G t, H t))
      (selfNTLow b v (x.1, y.1, z.1)) (selfNTLow b v (x.2.1, y.2.1, z.2.1))
      (selfNTLow b v (x.2.2, y.2.2, z.2.2)) (selfNULow ‖b‖ ‖v‖) := by
  intro ν hf hg hh
  have h₁ := self_nt_mul hf (self_nu_inner_r b b)
  have h₂ := self_nt_mul hg (self_nu_inner_r b v)
  have h₃ := self_nt_mul hh (self_nu_inner_r v v)
  exact self_nt_add a ha (self_nt_add a ha h₁ h₂) h₃

end HarmonicMap
