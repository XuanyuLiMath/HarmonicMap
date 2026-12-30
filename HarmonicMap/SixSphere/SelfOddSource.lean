module

public import HarmonicMap.Defs.SelfOdd
public import HarmonicMap.SixSphere.SelfRERow
public import HarmonicMap.SixSphere.SelfAxisFlip
public import HarmonicMap.SixSphere.SelfFrameReflection

/-!
# Reflection parity of the cubic source

III.3B.2, `main.tex` lines 12208–12217. The strong rows are even
under reflection in the last source coordinate. The exceptional
row is odd and is removed on the strong target.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

private theorem odd_source_row (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {R : 𝔼 ≃ₗᵢ[ℝ] 𝔼} {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (he : ∀ ξ : 𝔼, ∀ i, ⟪R ξ, e i⟫ = (if Fin.last 6 = i then (-1 : ℝ) else 1) * ⟪ξ, e i⟫)
    (ha : ∀ φ : 𝓛, ∀ f : 𝔼 → ℝ, ⇑φ =ᵐ[μ] (fun ξ => f ξ) →
      ⇑(T φ) =ᵐ[μ] fun ξ => f (R ξ))
    (i : Fin 7) {P : 𝓛} {c : Fin 7 → ℝ} {m : ℝ}
    (hp : ⇑P =ᵐ[μ] fun ξ => ⟪(ξ : 𝔼), e i⟫ * ((∑ j, c j * ⟪(ξ : 𝔼), e j⟫ ^ 2) - m)) :
    T P = (if Fin.last 6 = i then (-1 : ℝ) else 1) • P := by
  let g := fun ξ : 𝔼 => ⟪ξ, e i⟫ * ((∑ j, c j * ⟪ξ, e j⟫ ^ 2) - m)
  refine Lp.ext ((ha P g hp).trans ?_)
  filter_upwards [hp, Lp.coeFn_smul (if Fin.last 6 = i then (-1 : ℝ) else 1) P] with ξ hu ht
  have h (j) : ⟪R (ξ : 𝔼), e j⟫ ^ 2 = ⟪(ξ : 𝔼), e j⟫ ^ 2 := by
    rw [he, mul_pow]
    split <;> norm_num
  unfold g
  simp only [ht, Pi.smul_apply, smul_eq_mul, hu, h, he (ξ : 𝔼) i, mul_assoc]

/-- The same involution acts on all round degrees and on the cubic source. -/
theorem self_odd_source {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    (w : Fin 7 → ℝ) (b : Fin 7 → Fin 7 → ℝ) :
    let V := fun j => harmonicProj 6 1 (fun ξ => ⟪u ξ, f j⟫)
    let P := fun i => (sphericalHarmonic 6 3).starProjection
      (selfREField e (Matrix.diagonal w) b 16 V i)
    let σ := fun i => if Fin.last 6 = i then (-1 : ℝ) else 1
    ∃ T : 𝓛 →ₗᵢ[ℝ] 𝓛, Function.Involutive T ∧ (∀ φ ∈ sphericalHarmonic 6 0, T φ = φ) ∧
      (∀ i φ, T (sphereMul 6 (e i) φ) = σ i • sphereMul 6 (e i) (T φ)) ∧
      ∀ i, T (P i) = σ i • P i := by
  intro V P σ
  obtain ⟨R, hr, he⟩ := self_axis_flip e (Fin.last 6)
  obtain ⟨T, hT, ha, hm⟩ := self_axis_pullback hr e σ he
  exact ⟨T, hT, self_reflection_constants ha, hm, fun i =>
    odd_source_row e he ha i (self_re_row hu hA w b i).1⟩

/-- The cubic source has zero pairing with any strong, reflection-odd input. -/
theorem self_odd_source_zero {T : 𝓛 →ₗᵢ[ℝ] 𝓛} {P V : Fin 7 → 𝓛}
    (hp : ∀ i, T (P i) = (if Fin.last 6 = i then (-1 : ℝ) else 1) • P i)
    (hv : ∀ i, T (V i) = -V i) (hz : V (Fin.last 6) = 0) :
    (∑ i, ⟪P i, V i⟫) = 0 := by
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : Fin.last 6 = i
  · subst i
    rw [hz, inner_zero_right]
  · have h := T.inner_map_map (P i) (V i)
    rw [hp i, ite_eq_right hi, one_smul, hv, inner_neg_right] at h
    linarith only [h]

end HarmonicMap
