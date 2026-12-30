module

public import HarmonicMap.Sphere.DirStep

/-!
# Parity of the three lowered indices

III.3B.1, `main.tex` lines 12163–12193. Each occurrence of the last
index reverses the reflection sign. After three lowerings the output
is constant, so a negative sign forces the slice to vanish.
-/

open MeasureTheory

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem odd_constant_zero {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    {ψ : 𝓛} (hψ : ψ ∈ sphericalHarmonic 6 0) (ho : T ψ = -ψ) : ψ = 0 := by
  rw [h₀ ψ hψ] at ho
  have h : (2 : ℝ) • ψ = 0 := by rw [two_smul, ← sub_neg_eq_add, ← ho, sub_self]
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

/-- Reflection-odd inputs vanish on slices with zero or two last indices. -/
theorem self_odd_vanish (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hd : ∀ j i φ, T (dirStep 6 j (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • dirStep 6 j (e i) (T φ))
    {φ : 𝓛} (ho : T φ = -φ) :
    let F := fun i j k => dirStep 6 0 (e k) (dirStep 6 1 (e j) (dirStep 6 2 (e i) φ))
    (∀ i j k : Fin 6, F i.castSucc j.castSucc k.castSucc = 0) ∧
      ∀ i : Fin 6, F i.castSucc (Fin.last 6) (Fin.last 6) = 0 := by
  intro F
  have hn (i : Fin 6) : Fin.last 6 ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
  constructor
  · intro i j k
    apply odd_constant_zero h₀ (dirStep_mem _ _ _)
    simp only [hd, ho, ite_eq_right (hn _), one_smul, map_neg]
  · intro i
    apply odd_constant_zero h₀ (dirStep_mem _ _ _)
    simp only [hd, ho, ite_eq_right (hn _), ↓reduceIte, one_smul, neg_smul,
      map_neg, neg_neg]

/-- Reflection-even inputs vanish on slices with one or three last indices. -/
theorem self_odd_vanish_even (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hd : ∀ j i φ, T (dirStep 6 j (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • dirStep 6 j (e i) (T φ))
    {φ : 𝓛} (ho : T φ = φ) :
    let F := fun i j k => dirStep 6 0 (e k) (dirStep 6 1 (e j) (dirStep 6 2 (e i) φ))
    (∀ i j : Fin 6, F i.castSucc j.castSucc (Fin.last 6) = 0) ∧
      F (Fin.last 6) (Fin.last 6) (Fin.last 6) = 0 := by
  intro F
  have hn (i : Fin 6) : Fin.last 6 ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
  constructor
  · intro i j
    apply odd_constant_zero h₀ (dirStep_mem _ _ _)
    simp only [hd, ho, ite_eq_right (hn _), ↓reduceIte, one_smul, neg_smul]
  · apply odd_constant_zero h₀ (dirStep_mem _ _ _)
    simp only [hd, ho, ↓reduceIte, one_smul, neg_smul, map_neg, neg_neg]

end HarmonicMap
