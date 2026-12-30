module

public import HarmonicMap.SixSphere.SelfREThird
public import HarmonicMap.SixSphere.SelfREStrong
public import HarmonicMap.SixSphere.SelfREThirteen
public import HarmonicMap.SixSphere.SelfREWeak

/-!
# Mass of the angular cubic (RE13)

III.3A.3, `main.tex` lines 12008–12068. Choose all six angular
cubic components as round harmonics. Their squared norm is the
sum of two coefficient norms. Multiplying through by the variance
keeps the identity valid when all strong axes agree.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

/-- **(RE3), (RE13)** for the six strong rows, with a common cubic field. -/
theorem self_re_mass {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    {a δ : Fin 6 → ℝ} {ℓ v s : ℝ} (hs : 0 ≤ s)
    (hδ : ∑ i, δ i = 0) (hv : ∑ i, δ i ^ 2 = 7 * v)
    (ha : ∀ i, a i ^ 2 = (7 - ℓ) / 6 + δ i)
    (hα : ∀ i : Fin 6, α i.castSucc = Real.sqrt s * a i) :
    let S := ∑ i, a i
    let T := ∑ i, a i * δ i
    let R := ∑ i, ∑ j ∈ Ioi i, a i * a j * (δ i - δ j) ^ 2
    let Q := fun i j => -18 * a i * δ j - 16 * ((δ i - δ j) * a j - (S * δ i - T) / 6)
    let η := (∑ i, δ i ^ 3) / (7 * v)
    let ρ := R / (42 * v)
    let ε := (7 - ℓ) / 6 + η / 2 - ρ
    let Λ := 36 * ((7 - ℓ) / 6) - S ^ 2 - 6 * T ^ 2 / (7 * v)
    let b := fun i => (11.5 + 4.5 * δ i) * a i + 2 * (S * δ i - T)
    let V := fun j => harmonicProj 6 1 (fun ξ => ⟪u ξ, f j⟫)
    let P := fun i => (sphericalHarmonic 6 3).starProjection
      (selfREField e (Matrix.diagonal (selfREWeight δ)) (selfREArray δ) 16 V i)
    ∃ F : Fin 6 → 𝓛, (∀ i, F i ∈ sphericalHarmonic 6 3) ∧
      (∀ i, ⇑(F i) =ᵐ[μ] fun ξ => Real.sqrt s * ⟪(ξ : 𝔼), e i.castSucc⟫ *
        (∑ j : Fin 6, (Q i j - Q i i / 4) * ⟪(ξ : 𝔼), e j.castSucc⟫ ^ 2)) ∧
      (∀ i : Fin 6, ⇑(P i.castSucc) =ᵐ[μ] fun ξ =>
        Real.sqrt s * b i * ⟪(ξ : 𝔼), e i.castSucc⟫ *
          (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9) + F i ξ) ∧
      (∑ i, ‖F i‖ ^ 2) = 2 / 693 * (s * v) * (245 - 35 * ℓ - 966 * η + 30240 * ε + 224 * Λ) := by
  intro S T R Q η ρ ε Λ b V P
  have hQ (i) : ∑ j, Q i j = 0 := self_re_center a δ hδ i
  choose G hG hg hn using fun i => self_re_third e (hQ i) i
  let F := fun i => Real.sqrt s • G i
  have hf (i) : ⇑(F i) =ᵐ[μ] fun ξ => Real.sqrt s * ⟪(ξ : 𝔼), e i.castSucc⟫ *
      (∑ j : Fin 6, (Q i j - Q i i / 4) * ⟪(ξ : 𝔼), e j.castSucc⟫ ^ 2) := by
    filter_upwards [Lp.coeFn_smul (Real.sqrt s) (G i), hg i] with ξ h h'
    unfold F
    rw [h, Pi.smul_apply, smul_eq_mul, h', mul_assoc]
  refine ⟨F, fun i => Submodule.smul_mem _ _ (hG i), hf, ?_, ?_⟩
  · intro i
    refine (self_re_strong hu hA hδ hα i).trans ?_
    filter_upwards [hf i] with ξ h
    rw [h]
  · have he : (∑ i, ∑ j, Q i j ^ 2) + 1.5 * (∑ i, Q i i ^ 2) =
        v * (245 - 35 * ℓ - 966 * η + 30240 * ε + 224 * Λ) :=
      self_re_thirteen a δ hδ hv ha
    simp only [F, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hs, hn,
      ← mul_sum, sum_add_distrib]
    rw [he]
    ring

end HarmonicMap
