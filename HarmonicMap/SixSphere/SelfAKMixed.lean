module

public import HarmonicMap.SixSphere.SelfAKFirst
public import HarmonicMap.SixSphere.SelfAKSlice
public import HarmonicMap.SixSphere.SelfAxesIsometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Polarization of the angular moments

III.5A.1 of `main.tex`. Use the degree-two isometry and the sixth
moment with a repeated factor to evaluate both mixed moments.
-/

open MeasureTheory Metric Matrix Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem ak_mixed_integral (f g h : 𝕋 → ℝ) (hf : Continuous f)
    (hg : Continuous g) (hh : Continuous h) :
    (∫ η, f η * (g η + h η) ^ 2 ∂σ) =
      (∫ η, f η * g η ^ 2 ∂σ) + 2 * (∫ η, f η * g η * h η ∂σ) +
        (∫ η, f η * h η ^ 2 ∂σ) := by
  have h₁ : Integrable (fun η => f η * g η ^ 2) σ :=
    integrable_sphere_of_continuous 5 _ (hf.mul (hg.pow 2))
  have h₂ : Integrable (fun η => f η * g η * h η) σ :=
    integrable_sphere_of_continuous 5 _ ((hf.mul hg).mul hh)
  have h₃ : Integrable (fun η => f η * h η ^ 2) σ :=
    integrable_sphere_of_continuous 5 _ (hf.mul (hh.pow 2))
  rw [← integral_const_mul, ← integral_add h₁ (h₂.const_mul _)]
  have h₄ : Integrable (fun η => f η * g η ^ 2 + 2 * (f η * g η * h η)) σ :=
    h₁.add (h₂.const_mul _)
  rw [← integral_add h₄ h₃]
  exact integral_congr_ae (Filter.Eventually.of_forall fun η => by ring)

private theorem ak_mixed_add (S W : 𝕄) (η : 𝕋) :
    ⟪(η : 𝔽), Matrix.toEuclideanLin (S + W) η⟫ =
      ⟪(η : 𝔽), Matrix.toEuclideanLin S η⟫ + ⟪(η : 𝔽), Matrix.toEuclideanLin W η⟫ := by
  rw [map_add, LinearMap.add_apply, inner_add_right]

private theorem ak_mixed_continuous (A : 𝕄) :
    Continuous fun η : 𝕋 => (⟪(η : 𝔽), Matrix.toEuclideanLin A η⟫ : ℝ) :=
  continuous_subtype_val.inner
    ((Matrix.toEuclideanLin A).continuous_of_finiteDimensional.comp continuous_subtype_val)

/-- The mixed fourth moment, with the normalization used for the lowering cubic. -/
theorem self_ak_quadratic (S W : 𝕄) (hs : Sᵀ = S) (hs₀ : S.trace = 0)
    (hw : Wᵀ = W) (hw₀ : W.trace = 0) :
    let θ := fun (A : 𝕄) (w : 𝔽) => Real.sqrt 24 * ⟪w, Matrix.toEuclideanLin A w⟫
    (∫ η : 𝕋, θ S η * θ W η ∂σ) = (S * Wᵀ).trace := by
  intro θ
  have hc (A : 𝕄) : Continuous fun η : 𝕋 => θ A η :=
    continuous_const.mul (ak_mixed_continuous A)
  have h := ak_mixed_integral (fun _ => 1) _ _ continuous_const (hc S) (hc W)
  have hadd (η : 𝕋) : θ S η + θ W η = θ (S + W) η := by
    unfold θ
    rw [ak_mixed_add, mul_add]
  have hp (A : 𝕄) (ha : Aᵀ = A) (ha₀ : A.trace = 0) :
      (∫ η : 𝕋, θ A η ^ 2 ∂σ) = (A * Aᵀ).trace :=
    (self_axes_isometry A ha ha₀).1.trans (self_ak_trace A).symm
  have hswap : (W * Sᵀ).trace = (S * Wᵀ).trace := by
    rw [← trace_transpose (W * Sᵀ), transpose_mul, transpose_transpose]
  simp only [one_mul, hadd] at h
  rw [hp (S + W) (by rw [transpose_add, hs, hw]) (by rw [trace_add, hs₀, hw₀, zero_add]),
    hp _ hs hs₀, hp _ hw hw₀, transpose_add, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_add, trace_add, trace_add, trace_add, hswap] at h
  linarith only [h]

private theorem ak_triple_raw (T S W : 𝕄) (ht : Tᵀ = T) (ht₀ : T.trace = 0)
    (hs : Sᵀ = S) (hs₀ : S.trace = 0) (hw : Wᵀ = W) (hw₀ : W.trace = 0) :
    let q := fun (A : 𝕄) (η : 𝕋) => ⟪(η : 𝔽), Matrix.toEuclideanLin A η⟫
    60 * (∫ η, q T η * q S η * q W η ∂σ) = (S * T * Wᵀ).trace := by
  intro q
  have h := self_ak_slice T (S + W) ht ht₀ (by rw [transpose_add, hs, hw])
    (by rw [trace_add, hs₀, hw₀, zero_add])
  have hpol := ak_mixed_integral (q T) (q S) (q W) (ak_mixed_continuous _)
    (ak_mixed_continuous _) (ak_mixed_continuous _)
  have h' : 60 * (∫ η, q T η * (q S η + q W η) ^ 2 ∂σ) =
      (S * T * Sᵀ).trace + (S * T * Wᵀ).trace + ((S * T * Wᵀ).trace + (W * T * Wᵀ).trace) := by
    simp only [ak_mixed_add, transpose_add, Matrix.add_mul, Matrix.mul_add,
      trace_add] at h
    rw [self_ak_swap T W S ht] at h
    exact h
  rw [hpol, mul_add, mul_add, self_ak_slice T S ht ht₀ hs hs₀,
    self_ak_slice T W ht ht₀ hw hw₀] at h'
  linarith only [h']

/-- The three quadratics in (5A.1) contract to 1.6 times the matrix pairing. -/
theorem self_ak_triple (T S W : 𝕄) (ht : Tᵀ = T) (ht₀ : T.trace = 0)
    (hs : Sᵀ = S) (hs₀ : S.trace = 0) (hw : Wᵀ = W) (hw₀ : W.trace = 0) :
    let θ := fun (A : 𝕄) (w : 𝔽) => Real.sqrt 24 * ⟪w, Matrix.toEuclideanLin A w⟫
    let M := (Real.sqrt 24 / 4) • T
    (∫ η : 𝕋, θ T η * θ S η * θ W η ∂σ) = 1.6 * (S * M * Wᵀ).trace := by
  intro θ M
  let q := fun (A : 𝕄) (η : 𝕋) => ⟪(η : 𝔽), Matrix.toEuclideanLin A η⟫
  have he (η : 𝕋) :
      θ T η * θ S η * θ W η = (24 * Real.sqrt 24) * (q T η * q S η * q W η) := by
    change Real.sqrt 24 * q T η * (Real.sqrt 24 * q S η) * (Real.sqrt 24 * q W η) = _
    conv_rhs => lhs; lhs; rw [← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 24)]
    ring
  simp_rw [he]
  unfold M
  rw [integral_const_mul, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
    ← ak_triple_raw T S W ht ht₀ hs hs₀ hw hw₀]
  unfold q
  ring

end HarmonicMap
