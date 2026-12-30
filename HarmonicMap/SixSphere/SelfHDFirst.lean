module

public import HarmonicMap.Defs.SelfAKDiagonal
public import HarmonicMap.SixSphere.SelfAKFrame
public import HarmonicMap.SixSphere.SelfHTModeRotation
import HarmonicMap.SixSphere.SelfAWTwoLinear
import HarmonicMap.SixSphere.SelfOCFourMass
import HarmonicMap.SixSphere.SelfOCFourTrace
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# First angular diagonal of the strong field

III.5A.1 and III.5B.1 of `main.tex`, (W7) and (AK0). The raising
contraction gives the symmetric trace-free part and the lowering
contraction gives the trace. The residual mass is the skew part.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽

/-- The degree-one mass formula applies also to the radial derivative field. -/
theorem self_hd_first_mass {F : 𝔽 → 𝔽} (hF : Continuous fun η : 𝕋 => F η) :
    let q := fun k => harmonicProj 5 1 (fun η : 𝕋 => F η k)
    let P := Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋, F η i * (η : 𝔽) j ∂σ)
    (∑ k, ‖q k‖ ^ 2) = ‖P‖ ^ 2 / 6 := by
  intro q P
  symm
  refine self_oc_four_mass P (V := q) fun k => ?_
  filter_upwards [(self_angular_linear hF).1] with η hη
  exact congrArg (fun v : 𝔽 => v k) hη

/-- The first angular part of the rotation and contraction diagonal in matrix coordinates. -/
theorem self_hd_first {F : 𝔽 → 𝔽} (hF : ContDiffOn ℝ ∞ (homExt F) {0}ᶜ) (z : ℝ) :
    let q := fun k => harmonicProj 5 1 (fun η : 𝕋 => F η k)
    let j := fun k => harmonicProj 5 1 (fun η : 𝕋 => currentOperator F η k)
    let C := ∑ k, ⟪j k, q k⟫
    let M := ∑ k, ‖q k‖ ^ 2
    let A := ‖(selfModeU 1)⁻¹ • (∑ k, degreeStep 5 2 k (q k))‖ ^ 2
    let L := ‖(selfModeV 1)⁻¹ • (∑ k, degreeStep 5 0 k (q k))‖ ^ 2
    let N := M - A - L
    let P := Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋, F η i * (η : 𝔽) j ∂σ)
    let s := 1 - z ^ 2
    let r := Real.sqrt s
    let x := z ^ 2
    let k := 1 + 0.10 * x
    let lam := 5.1 * k ^ 2 - 4.5 * 0.68 * k
    let D₀ := r * (39.6812 - 9.8865 * x)
    let V₀ := 30.15375 * s - 3.2385 * s ^ 2 - 0.14025 * s ^ 3
    M = ‖P‖ ^ 2 / 6 ∧
      lam * (C - 5 * M) - D₀ * M + V₀ * (N + 3 / 4 * A) =
        selfAKDiagonal (selfAKSym P) (selfAKSkew P) (-P.trace / 6) z := by
  intro q j C M A L N P s r x k lam D₀ V₀
  have hc : Continuous fun η : 𝕋 => F η := continuous_sphere_restrict hF.continuousOn
  have hm : M = ‖P‖ ^ 2 / 6 := self_hd_first_mass hc
  refine ⟨hm, ?_⟩
  have hC : C = M + ((0 : ℕ) + 4 : ℝ) * L - ((0 : ℕ) + 2 : ℝ) * A :=
    (self_ht_mode_rotation 0 hF).2
  have hL : L = selfAKTrace P ^ 2 := by
    refine self_oc_four_trace P (B := q) fun i => ?_
    filter_upwards [(self_angular_linear hc).1] with η hη
    exact congrArg (fun v : 𝔽 => v i) hη
  obtain ⟨hs, ht, -, -, hP⟩ := self_ak_frame P
  have hA : A = ‖selfAKSym P‖ ^ 2 := by
    have hu : (selfModeU 1)⁻¹ = 2 := by
      rw [show selfModeU 1 = Real.sqrt ((1 / 2 : ℝ) ^ 2) by
            unfold selfModeU; congr 1; norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num
    have he : (2 : ℝ) • (∑ k, degreeStep 5 2 k (q k)) =
        harmonicProj 5 2 (fun η : 𝕋 => selfAKTheta (selfAKSym P) η) :=
      (self_aw_two_linear hc).2.2
    unfold A
    rw [hu, he]
    exact congrArg (fun a : ℝ => a ^ 2) (self_aw_two_isometry _ hs ht).1
  rw [neg_div]
  change _ = (-6 * lam - D₀ + 0.75 * V₀) * ‖selfAKSym P‖ ^ 2 +
    (-4 * lam - D₀ + V₀) * ‖selfAKSkew P‖ ^ 2 - D₀ * selfAKTrace P ^ 2
  unfold N
  rw [hC, hA, hL, hm, hP, Nat.cast_zero]
  ring

end HarmonicMap
