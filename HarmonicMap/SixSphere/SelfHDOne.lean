module

public import HarmonicMap.SixSphere.SelfHDMatrix
public import HarmonicMap.Defs.SelfAKSquare
import HarmonicMap.SixSphere.SelfHDCoupling
import HarmonicMap.SixSphere.SelfAKLinkProfiles
import HarmonicMap.SixSphere.SelfAKLinkFamily
import HarmonicMap.SixSphere.SelfAKDiagonalSplit
import HarmonicMap.SixSphere.SelfAKLinearContinuous
import HarmonicMap.SixSphere.SelfAKOddSquare
import HarmonicMap.SixSphere.SelfAKSquareContinuous
import HarmonicMap.SixSphere.SelfAngularL2Matrix
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Tactic.Linarith

/-!
# First and third angular terms on the two height profiles

III.5A.1, III.5B and III.5H of `main.tex`. The even height profile is
the odd round component in degree three. Its first and third terms also
include the linear term of (AX5) before square completion.
-/

open MeasureTheory Metric Set Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem hd_one_linear (F : 𝔽 → 𝔽) (hf : Continuous fun η : 𝕋 => F η)
    (T M : 𝕄) (hm : selfHDMatrix F = M) :
    let P := selfAKSym M + selfAKSkew M - (selfAKTrace M / Real.sqrt 6) • (1 : 𝕄)
    (∫ η : 𝕋, selfAKTheta T η * ⟪degreePart 5 1 F η, degreePart 5 1 F η⟫ ∂σ) =
      ∫ η : 𝕋, selfAKTheta T η * ⟪selfAKLinear P η, selfAKLinear P η⟫ ∂σ := by
  subst M
  refine integral_congr_ae ?_
  filter_upwards [self_hd_matrix_linear hf] with η hη
  rw [hη]

private theorem hd_one_even_sum (u d r j c t i l e : ℝ)
    (h : r * e = r * c + t - i + l) :
    u + d + r * (j + c) + (t - i) + l = u + d + r * (j + e) := by linarith only [h]

private theorem hd_one_odd_sum (u d r j c t i e : ℝ) (h : r * e = r * c + t - i) :
    u + d + r * (j + c) + (t - i) = u + d + r * (j + e) := by linarith only [h]

/-- In the even height profile the extra linear test supplies the shift by T. -/
theorem self_hd_one_even {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (T : 𝕄) (hT : Tᵀ = T) (ht : T.trace = 0)
    (X : ℝ → 𝕄) (cX : ContinuousOn X (Icc (-1) 1)) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪u (Z t w), f k.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪conformalField u a (Z t w), f k.castSucc⟫ : ℝ))
    let F := fun (c : ℝ) t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
    let D := fun (c : ℝ) t w => (1 / 2 : ℝ) • (d t w - c • d (-t) w)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let A₀ := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (Z t η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let D₀ := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      ⟪conformalField u a (Z t η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
    let O := fun t => (1 / 2 : ℝ) • (A₀ t + A₀ (-t))
    let E := fun t => (1 / 2 : ℝ) • (D₀ t - D₀ (-t))
    let S := fun t => selfAKSym (O t)
    let N := fun t => selfAKSkew (O t)
    let h := fun t => selfAKTrace (O t)
    let U := fun t => (selfWRBc + 1.14 * (1 - t ^ 2)) * (‖E t‖ ^ 2 / 6)
    let D₁ := fun t => selfAKDiagonal (S t) (N t) (h t) t
    let P := fun t => S t + N t - (h t / Real.sqrt 6) • (1 : 𝕄)
    let J := fun t => ∫ η : 𝕋, selfAKTheta T η *
      ⟪selfAKLinear (P t) η, selfAKLinear (P t) η⟫ ∂σ
    let W := fun t => T - (selfAKRatio t / 2) • S t
    let B₃ := fun t => degreePart 5 3 (F 1 t)
    let E₃ := fun t => selfAKCubicEnergy (B₃ t) (selfAKProduct T (P t)) (X t) (W t)
      (Real.sqrt 3 * (1 / 2))
    let V₃ := fun t => U t + D₁ t + r t * (J t + E₃ t)
    (∀ t ∈ Icc (-1 : ℝ) 1, (X t)ᵀ = X t ∧ (X t).trace = 0 ∧
      ∀ Y : 𝕄, Yᵀ = Y → Y.trace = 0 →
        (∫ η : 𝕋, ⟪B₃ t η - selfAKLower (X t) η, selfAKLower Y η⟫ ∂σ) = 0) →
    Integrable V₃ ν ∧ ∀ t ∈ Icc (-1 : ℝ) 1,
      selfHDOne (F 1 t) (D 1 t) t T true +
        Real.sqrt 3 * r t * (∫ η : 𝕋, ⟪F 1 t η, selfAKLower T η⟫ ∂σ) = V₃ t := by
  intro B a r Z q d F D ν A₀ D₀ O E S N h U D₁ P J W B₃ E₃ V₃ hx
  obtain ⟨hf, cf⟩ := self_ak_link_family hu e f 1
  constructor
  · obtain ⟨cs, cn, ch, -, cu⟩ := self_ak_link_profiles hu e f 1
    simp only [one_smul] at cs cn ch cu
    have cp : ContinuousOn P (Icc (-1) 1) :=
      (cs.add cn).sub ((ch.div_const _).smul continuousOn_const)
    have cw : ContinuousOn W (Icc (-1) 1) :=
      continuousOn_const.sub ((self_ak_ratio.1.continuousOn.div_const _).smul cs)
    have ce : ContinuousOn E₃ (Icc (-1) 1) :=
      (self_ak_square_continuous (self_angular_l2_projection (F := F 1) cf 3).2
        (self_angular_l2_product T cp).2 cX cX cw _).1
    have cr : ContinuousOn r (Icc (-1) 1) :=
      (continuous_const.sub (continuous_id.pow 2)).sqrt.continuousOn
    exact self_pair_integrable a (e.norm_eq_one _)
      ((cu.add (self_ak_diagonal_continuous cs cn ch)).add
        (cr.mul ((self_ak_linear_continuous T cp).add ce)))
  · intro t hz
    have hm : selfHDMatrix (F 1 t) = O t ∧ selfHDMatrix (D 1 t) = E t := by
      have hM : selfHDMatrix (F 1 t) = (1 / 2 : ℝ) • (A₀ t + (1 : ℝ) • A₀ (-t)) ∧
          selfHDMatrix (D 1 t) = (1 / 2 : ℝ) • (D₀ t - (1 : ℝ) • D₀ (-t)) :=
        self_hd_matrix hu e f 1 t hz
      rw [one_smul, one_smul] at hM
      exact hM
    obtain ⟨hx₁, hx₂, hx₃⟩ := hx t hz
    have hc := self_hd_coupling_even (F 1 t) (hf t hz) T hT ht (O t) hm.1.symm hz
      (X t) hx₁ hx₂ hx₃
    dsimp only [selfHDOne, ite_true]
    rw [hm.1, hm.2, hd_one_linear (F 1 t) (hf t hz) T (O t) hm.1]
    exact hd_one_even_sum _ _ _ _ _ _ _ _ _ hc

/-- In the odd height profile the cubic has the uniform weight 155. -/
theorem self_hd_one_odd {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) (T : 𝕄) (hT : Tᵀ = T) (ht : T.trace = 0) :
    let B := fun y : 𝔽 => ∑ j : Fin 6, (y j : ℝ) • e j.castSucc
    let a := e (Fin.last 6)
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let Z := fun t (w : 𝔽) => B (r t • w) + t • a
    let q := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪u (Z t w), f k.castSucc⟫ : ℝ)) - w
    let d := fun t w => WithLp.toLp 2 (fun k : Fin 6 =>
      (⟪conformalField u a (Z t w), f k.castSucc⟫ : ℝ))
    let F := fun (c : ℝ) t w => (1 / 2 : ℝ) • (q t w + c • q (-t) w)
    let D := fun (c : ℝ) t w => (1 / 2 : ℝ) • (d t w - c • d (-t) w)
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let A₀ := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      (⟪u (Z t η), f i.castSucc⟫ - (η : 𝔽) i) * (η : 𝔽) j ∂σ)
    let D₀ := fun t => Matrix.of (fun i j : Fin 6 => 6 * ∫ η : 𝕋,
      ⟪conformalField u a (Z t η), f i.castSucc⟫ * (η : 𝔽) j ∂σ)
    let O := fun t => (1 / 2 : ℝ) • (A₀ t - A₀ (-t))
    let E := fun t => (1 / 2 : ℝ) • (D₀ t + D₀ (-t))
    let S := fun t => selfAKSym (O t)
    let N := fun t => selfAKSkew (O t)
    let h := fun t => selfAKTrace (O t)
    let U := fun t => (selfWRBc + 1.14 * (1 - t ^ 2)) * (‖E t‖ ^ 2 / 6)
    let D₁ := fun t => selfAKDiagonal (S t) (N t) (h t) t
    let P := fun t => S t + N t - (h t / Real.sqrt 6) • (1 : 𝕄)
    let J := fun t => ∫ η : 𝕋, selfAKTheta T η *
      ⟪selfAKLinear (P t) η, selfAKLinear (P t) η⟫ ∂σ
    let B₃ := fun t => degreePart 5 3 (F (-1) t)
    let C := fun t => selfAKCubic T (P t) (S t) (-selfAKRatio t / 4)
    let E₃ := fun t => ∫ η : 𝕋, 155 * ‖B₃ t η‖ ^ 2 + 2 * ⟪C t η, B₃ t η⟫ ∂σ
    let V := fun t => U t + D₁ t + r t * (J t + E₃ t)
    Integrable V ν ∧ ∀ t ∈ Icc (-1 : ℝ) 1, selfHDOne (F (-1) t) (D (-1) t) t T false = V t := by
  intro B a r Z q d F D ν A₀ D₀ O E S N h U D₁ P J B₃ C E₃ V
  obtain ⟨hf, cf⟩ := self_ak_link_family hu e f (-1)
  constructor
  · obtain ⟨cs, cn, ch, -, cu⟩ := self_ak_link_profiles hu e f (-1)
    simp only [neg_one_smul, ← sub_eq_add_neg, sub_neg_eq_add] at cs cn ch cu
    have cp : ContinuousOn P (Icc (-1) 1) :=
      (cs.add cn).sub ((ch.div_const _).smul continuousOn_const)
    have ce : ContinuousOn E₃ (Icc (-1) 1) :=
      (self_ak_odd_square T (b := F (-1)) cf cp cs self_ak_ratio.1.continuousOn).1
    have cr : ContinuousOn r (Icc (-1) 1) :=
      (continuous_const.sub (continuous_id.pow 2)).sqrt.continuousOn
    exact self_pair_integrable a (e.norm_eq_one _)
      ((cu.add (self_ak_diagonal_continuous cs cn ch)).add
        (cr.mul ((self_ak_linear_continuous T cp).add ce)))
  · intro t hz
    have hm : selfHDMatrix (F (-1) t) = O t ∧ selfHDMatrix (D (-1) t) = E t := by
      have hM : selfHDMatrix (F (-1) t) = (1 / 2 : ℝ) • (A₀ t + (-1 : ℝ) • A₀ (-t)) ∧
          selfHDMatrix (D (-1) t) = (1 / 2 : ℝ) • (D₀ t - (-1 : ℝ) • D₀ (-t)) :=
        self_hd_matrix hu e f (-1) t hz
      rw [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, sub_neg_eq_add] at hM
      exact hM
    have hc := self_hd_coupling_odd (F (-1) t) (hf t hz) T hT ht (O t) hm.1.symm hz
    dsimp only [selfHDOne, Bool.false_eq_true, ite_false]
    rw [hm.1, hm.2, hd_one_linear (F (-1) t) (hf t hz) T (O t) hm.1]
    exact hd_one_odd_sum _ _ _ _ _ _ _ _ hc

end HarmonicMap
