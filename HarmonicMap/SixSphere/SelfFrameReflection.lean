module

public import HarmonicMap.SixSphere.SelfFlipDegree

/-!
# Reflection and the quadratic slices of a harmonic

III.1.26, `main.tex` lines 10158–10181. The pullback acts on
each twice-lowered quadratic slice by the product of two signs.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ

/-- Pullbacks fix degree-zero harmonics. -/
theorem self_reflection_constants {R : 𝔼 ≃ₗᵢ[ℝ] 𝔼} {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (ha : ∀ φ : 𝓛, ∀ f : 𝔼 → ℝ, ⇑φ =ᵐ[μ] (fun ξ => f ξ) →
      ⇑(T φ) =ᵐ[μ] fun ξ => f (R ξ)) :
    ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ := by
  intro φ hφ
  obtain ⟨P, hP, -, hae⟩ := exists_harmonicPoly_of_mem hφ
  obtain ⟨c, hc⟩ := evalPoly_homogeneous_zero_const 6 P hP
  have h : ⇑φ =ᵐ[μ] fun _ => c :=
    hae.trans (Filter.Eventually.of_forall fun ξ => hc ξ)
  exact Lp.ext ((ha φ (fun _ => c) h).trans h.symm)

/-- A slice is even in a coordinate if the index occurs zero or two times. -/
theorem self_reflection_slice (e : OrthonormalBasis (Fin 7) ℝ 𝔼) (k : Fin 7)
    {T : 𝓛 →ₗᵢ[ℝ] 𝓛} (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hd : ∀ j i φ, T (dirStep 6 j (e i) φ) =
      (if k = i then (-1 : ℝ) else 1) • dirStep 6 j (e i) (T φ))
    (φ : 𝓛) (c d : Fin 7) :
    let C := fun ψ => dirStep 6 0 (e d) (dirStep 6 1 (e c) ψ)
    C (T φ) = if c = k ↔ d = k then C φ else -C φ := by
  intro C
  have h := h₀ _ (dirStep_mem (d := 6) 0 (e d) (dirStep 6 1 (e c) φ))
  rw [hd, hd, map_smul] at h
  unfold C
  split_ifs at h ⊢ <;> simp only [neg_smul, one_smul, neg_neg, neg_eq_iff_eq_neg] at h <;>
    first | exact h | grind only

/-- The odd part under the last reflection has only mixed entries. -/
theorem self_reflection_mixed (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {T : 𝓛 →ₗᵢ[ℝ] 𝓛} (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hd : ∀ j i φ, T (dirStep 6 j (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • dirStep 6 j (e i) (T φ))
    (φ : 𝓛) (c d : Fin 7) (h : c = Fin.last 6 ↔ d = Fin.last 6) :
    dirStep 6 0 (e d) (dirStep 6 1 (e c) ((2 : ℝ)⁻¹ • (φ - T φ))) = 0 := by
  have h' := self_reflection_slice e (Fin.last 6) h₀ hd φ c d
  dsimp only at h'
  rw [ite_eq_left h] at h'
  rw [map_smul, map_sub, map_smul, map_sub, h', sub_self, smul_zero]

end HarmonicMap
