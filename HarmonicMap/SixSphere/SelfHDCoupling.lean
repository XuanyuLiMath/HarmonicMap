module

public import HarmonicMap.SixSphere.SelfHDCouplingPair
public import HarmonicMap.Defs.SelfAKSquare
public import HarmonicMap.Defs.SelfAKDiagonal
import HarmonicMap.SixSphere.SelfAKDiagonal
import HarmonicMap.SixSphere.SelfECRecover
import HarmonicMap.SixSphere.SelfECTranslate
import HarmonicMap.Analysis.L2Parseval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two cubic energies before square completion

III.5A.1, (5A.1)–(5A.2) of `main.tex`. The even latitude profile has
the additional linear term from (AX5) and two distinct cubic weights.
The odd latitude profile has a single weight of 155.
-/

open MeasureTheory Metric Matrix Finset Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem hd_ratio {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    let s := 1 - z ^ 2
    30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3 = Real.sqrt s * selfAKRatio z := by
  have h : 0 ≤ 1 - z ^ 2 := by nlinarith only [hz.1, hz.2]
  have hr : Real.sqrt (1 - z ^ 2) ≤ 1 := by
    nlinarith only [Real.sq_sqrt h, sq_nonneg z]
  have ht := (self_ak_lowering (Real.sqrt_nonneg _) hr).1
  rw [Real.sq_sqrt h, sub_sub_cancel] at ht
  exact ht

private theorem hd_cubic_mass (F : 𝔽 → 𝔽) :
    let B := fun k => harmonicProj 5 3 (fun η : 𝕋 => F η k)
    (∫ η : 𝕋, ‖degreePart 5 3 F η‖ ^ 2 ∂σ) = ∑ k, ‖B k‖ ^ 2 := by
  intro B
  simp_rw [EuclideanSpace.real_norm_sq_eq (degreePart 5 3 F _)]
  change (∫ η : 𝕋, ∑ k, B k η ^ 2 ∂σ) = _
  rw [integral_finsetSum _ fun k _ => (Lp.memLp (B k)).integrable_sq]
  refine sum_congr rfl fun k _ => ?_
  rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ Filter.EventuallyEq.rfl
    Filter.EventuallyEq.rfl]
  simp only [sq]

private theorem hd_shift (T P W : 𝕄) (a : ℝ) (B : 𝕋 → 𝔽) (hb : MemLp B 2 σ)
    (g : 𝕋 → ℝ) (hg : Integrable g σ) :
    (∫ η : 𝕋, g η + 2 * ⟪selfAKProduct T P η + a • selfAKLower W η, B η⟫ ∂σ) =
      (∫ η, g η ∂σ) + 2 * ((∫ η, ⟪selfAKProduct T P η, B η⟫ ∂σ) +
        a * (∫ η, ⟪selfAKLower W η, B η⟫ ∂σ)) := by
  have hp : MemLp (selfAKProduct T P) 2 σ :=
    self_ak_degree_mem (fun w => selfAKTheta T w • selfAKLinear P w) 3
  have ip := self_ak_inner_integrable hp hb
  have iw := self_ak_inner_integrable (self_ak_lower_mem W) hb
  have isum : Integrable (fun η => ⟪selfAKProduct T P η, B η⟫ +
      a * ⟪selfAKLower W η, B η⟫) σ := ip.add (iw.const_mul a)
  simp only [inner_add_left, real_inner_smul_left]
  rw [integral_add hg (isum.const_mul _), integral_const_mul,
    integral_add ip (iw.const_mul a), integral_const_mul]

private theorem hd_test (T S : 𝕄) (c : ℝ) (B : 𝕋 → 𝔽) (hb : MemLp B 2 σ) :
    (∫ η : 𝕋, ⟪selfAKLower (T - c • S) η, B η⟫ ∂σ) =
      (∫ η, ⟪selfAKLower T η, B η⟫ ∂σ) - c * (∫ η, ⟪selfAKLower S η, B η⟫ ∂σ) := by
  have he (w : 𝔽) : selfAKLower (T - c • S) w = selfAKLower T w - c • selfAKLower S w := by
    rw [sub_eq_add_neg, ← neg_smul, self_ak_lower_add, self_ec_lower_smul, neg_smul,
      sub_eq_add_neg]
  simp_rw [he, inner_sub_left, real_inner_smul_left]
  rw [integral_sub (self_ak_inner_integrable (self_ak_lower_mem T) hb)
    ((self_ak_inner_integrable (self_ak_lower_mem S) hb).const_mul c), integral_const_mul]

/-- The even-height cubic, with weights 150 and 100 and the linear lowering term. -/
theorem self_hd_coupling_even (F : 𝔽 → 𝔽) (hF : Continuous fun η : 𝕋 => F η)
    (T : 𝕄) (hT : Tᵀ = T) (ht : T.trace = 0)
    (M : 𝕄) (hm : M = Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋, F η i * (η : 𝔽) j ∂σ))
    {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1)
    (X : 𝕄) (hx : Xᵀ = X) (hx₀ : X.trace = 0)
    (hp : ∀ W : 𝕄, Wᵀ = W → W.trace = 0 →
      (∫ η : 𝕋, ⟪degreePart 5 3 F η - selfAKLower X η, selfAKLower W η⟫ ∂σ) = 0) :
    let S := selfAKSym M
    let P := S + selfAKSkew M - (selfAKTrace M / Real.sqrt 6) • (1 : 𝕄)
    let B₁ := degreePart 5 1 F
    let B₃ := degreePart 5 3 F
    let x := fun i k => harmonicProj 5 i (fun η : 𝕋 => F η k)
    let A := (selfModeU 1)⁻¹ • (∑ k, degreeStep 5 2 k (x 1 k))
    let L := (selfModeV 3)⁻¹ • (∑ k, degreeStep 5 2 k (x 3 k))
    let M₃ := ∑ k, ‖x 3 k‖ ^ 2
    let s := 1 - z ^ 2
    let r := Real.sqrt s
    let V₀ := 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3
    let W := T - (selfAKRatio z / 2) • S
    let E₃ := selfAKCubicEnergy B₃ (selfAKProduct T P) X W (Real.sqrt 3 * (1 / 2))
    let C := 150 * ‖L‖ ^ 2 + 100 * (M₃ - ‖L‖ ^ 2)
    r * E₃ = r * C + 2 * r * (∫ η : 𝕋, selfAKTheta T η * ⟪B₁ η, B₃ η⟫ ∂σ) -
      Real.sqrt 3 / 2 * V₀ * ⟪A, L⟫ + Real.sqrt 3 * r * (∫ η : 𝕋, ⟪F η, selfAKLower T η⟫ ∂σ) := by
  intro S P B₁ B₃ x A L M₃ s r V₀ W E₃ C
  obtain ⟨h₁, h₂, h₃⟩ := self_hd_coupling_pair F hF T hT ht M hm
  have hb : MemLp B₃ 2 σ := self_ak_degree_mem F 3
  have hi := self_ak_lower_mem X
  have ir : MemLp (fun η => B₃ η - selfAKLower X η) 2 σ := hb.sub hi
  let g := fun η : 𝕋 => 150 * ‖selfAKLower X η‖ ^ 2 + 100 * ‖B₃ η - selfAKLower X η‖ ^ 2
  have ig : Integrable g σ := (hi.norm.integrable_sq.const_mul _).add
    (ir.norm.integrable_sq.const_mul _)
  have eg : (∫ η, g η ∂σ) = 100 * (M₃ + 0.5 * ‖L‖ ^ 2) := by
    unfold g
    rw [integral_add (hi.norm.integrable_sq.const_mul _)
      (ir.norm.integrable_sq.const_mul _), integral_const_mul, integral_const_mul]
    exact (self_ec_recover F hF X hx hx₀ hp).symm
  have hv : V₀ = r * selfAKRatio z := hd_ratio hz
  have he := hd_shift T P W (Real.sqrt 3 * (1 / 2)) B₃ hb g ig
  change E₃ = _ at he
  rw [he, eg, h₁, hd_test T S _ B₃ hb, h₃, h₂, hv]
  unfold C
  ring

/-- The odd-height cubic, with the common weight 155. -/
theorem self_hd_coupling_odd (F : 𝔽 → 𝔽) (hF : Continuous fun η : 𝕋 => F η)
    (T : 𝕄) (hT : Tᵀ = T) (ht : T.trace = 0)
    (M : 𝕄) (hm : M = Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋, F η i * (η : 𝔽) j ∂σ))
    {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    let S := selfAKSym M
    let P := S + selfAKSkew M - (selfAKTrace M / Real.sqrt 6) • (1 : 𝕄)
    let B₁ := degreePart 5 1 F
    let B₃ := degreePart 5 3 F
    let x := fun i k => harmonicProj 5 i (fun η : 𝕋 => F η k)
    let A := (selfModeU 1)⁻¹ • (∑ k, degreeStep 5 2 k (x 1 k))
    let L := (selfModeV 3)⁻¹ • (∑ k, degreeStep 5 2 k (x 3 k))
    let M₃ := ∑ k, ‖x 3 k‖ ^ 2
    let s := 1 - z ^ 2
    let r := Real.sqrt s
    let V₀ := 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3
    let Q := selfAKCubic T P S (-selfAKRatio z / 4)
    let E₃ := ∫ η : 𝕋, 155 * ‖B₃ η‖ ^ 2 + 2 * ⟪Q η, B₃ η⟫ ∂σ
    r * E₃ = r * (155 * M₃) + 2 * r * (∫ η : 𝕋, selfAKTheta T η * ⟪B₁ η, B₃ η⟫ ∂σ) -
      Real.sqrt 3 / 2 * V₀ * ⟪A, L⟫ := by
  intro S P B₁ B₃ x A L M₃ s r V₀ Q E₃
  obtain ⟨h₁, h₂, -⟩ := self_hd_coupling_pair F hF T hT ht M hm
  have hb : MemLp B₃ 2 σ := self_ak_degree_mem F 3
  have he := hd_shift T P S (Real.sqrt 3 * (-selfAKRatio z / 4)) B₃ hb
    (fun η => 155 * ‖B₃ η‖ ^ 2) (hb.norm.integrable_sq.const_mul _)
  change E₃ = _ at he
  have hv : V₀ = r * selfAKRatio z := hd_ratio hz
  have em : (∫ η, ‖B₃ η‖ ^ 2 ∂σ) = M₃ := hd_cubic_mass F
  rw [he, integral_const_mul, em, h₁, h₂, hv]
  ring

end HarmonicMap
