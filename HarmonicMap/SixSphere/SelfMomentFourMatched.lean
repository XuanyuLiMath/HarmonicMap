module

public import HarmonicMap.SixSphere.SelfMomentFourTail
public import HarmonicMap.SixSphere.SelfOddStrongData
public import HarmonicMap.SixSphere.SelfOddBlocks
public import HarmonicMap.SixSphere.SelfOddEnergy
import HarmonicMap.SixSphere.AngularFrame
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Ring

/-!
# Matched strong residual for (M.4)

III.3E.3, `main.tex` lines 13223–13258. Expose the angular-three
source and its orthogonality, in addition to its squared norm.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

/-- The retained angular-three square on the singular frame of the link. -/
theorem self_moment_four_matched {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α x : Fin 7 → ℝ}
    (hA : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (hα : ∀ i, 0 ≤ α i) (hα₂ : ∀ i, α i ^ 2 = firstHarmonicMass u * x i)
    {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let m := Real.sqrt v
    let X := fun j i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    let P := fun i => (sphericalHarmonic 6 3).starProjection
      (selfREField e (Matrix.diagonal (selfREWeight δ)) (selfREArray δ) 16 (X 1) i)
    let V := fun i => X (2 * i + 3)
    let E := fun i => selfRadialEven T (selfStrongTarget (V i))
    let s := firstHarmonicMass u
    let a := fun i : Fin 6 => Real.sqrt (x i.castSucc)
    let c := Real.sqrt (16 * s / 6237)
    let k := (99 : ℝ) / 128
    let J := sphericalHarmonic 6 5 ⊓ LinearMap.ker (dirStep 6 4 (e (Fin.last 6))).toLinearMap
    let N := ∑ r, ‖J.starProjection (E 1 r)‖ ^ 2
    let S := ∑ i, a i
    let t := ∑ i, a i * δ i
    let b := fun i => (11.5 + 4.5 * δ i) * a i + 2 * (S * δ i - t)
    let η := (∑ i, δ i ^ 3) / (7 * v)
    let d := 15.36 - 12.9 * v
    let D := 16.70 - 20.1 * m - 37.7 * v
    let Di := fun i => d + 38 / 13 * δ i - 3.44 * δ i ^ 2
    let R := ∑ i, ∑ j ∈ Ioi i, a i * a j * (δ i - δ j) ^ 2
    let ρ := R / (42 * v)
    let ε := (7 - ℓ) / 6 + η / 2 - ρ
    let Λ := 36 * ((7 - ℓ) / 6) - S ^ 2 - 6 * t ^ 2 / (7 * v)
    ∃ U : Fin 6 → 𝓛, (∀ i, U i ∈ sphericalHarmonic 6 3) ∧
      (∀ i, ⇑(U i) =ᵐ[μ] fun ξ => Real.sqrt (6237 / 16) * ⟪(ξ : 𝔼), e i.castSucc⟫ *
        (⟪(ξ : 𝔼), e (Fin.last 6)⟫ ^ 2 - 1 / 9)) ∧
      (∀ i j, ⟪U i, U j⟫ = if i = j then 1 else 0) ∧
    let A := fun i j => ⟪U j, E 0 i⟫
    let Z := fun i => E 0 i - ∑ j, A i j • U j
    ∃ F : Fin 6 → 𝓛,
      (∀ i : Fin 6, P i.castSucc = (c * b i) • U i + F i) ∧
      (∀ i j, ⟪U j, F i⟫ = 0) ∧
      (∑ i, ‖F i‖ ^ 2) = 2 / 693 * (s * v) * (245 - 35 * ℓ - 966 * η + 30240 * ε + 224 * Λ) ∧
    let T₃ := fun i j : Fin 6 => A i.castSucc j - (if i = j then c * k * a i else 0)
    let C := (2 / 693 * (s * v) * (245 - 35 * ℓ - 966 * η + 30240 * ε + 224 * Λ)) / D +
      c ^ 2 * (2 * k * (11.5 * (7 - ℓ) + 31.5 * v) -
        k ^ 2 * (d * (7 - ℓ) + 7 * (38 / 13) * v - 3.44 * (7 * v) * ((7 - ℓ) / 6 + η)))
    11.68 * (∑ i, ∑ j, T₃ i j ^ 2) + (∑ i, 2 * c * (k * Di i * a i - b i) * T₃ i i) - C +
      D * (∑ i : Fin 6, ‖Z i.castSucc - D⁻¹ • F i‖ ^ 2) +
      18.8 * (selfOddMass (E 1) - N) + 30 * N +
      0.60 * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 7) * selfOddMass (E (i + 2))) ≤
      selfOddCost e δ P E := by
  intro ℓ v δ m X P V E s a c k J N S t b η d D Di R ρ ε Λ
  obtain ⟨hx, h7, -⟩ := frame_facts hF hs
  obtain ⟨hδ, hδ₂, -⟩ := self_re_spread h7 hl hv'
  have ha (i) : a i ^ 2 = (7 - ℓ) / 6 + δ i := by
    unfold a δ
    rw [Real.sq_sqrt (hx _)]
    ring
  have ha' (i : Fin 6) : α i.castSucc = Real.sqrt s * a i := by
    unfold a s
    rw [← Real.sqrt_mul hs.le, ← hα₂, Real.sqrt_sq (hα _)]
  obtain ⟨U, F, hU, he, horth, -, hp, ho, hc⟩ :=
    self_odd_strong_data hu hA hs.le hδ hδ₂ ha ha'
  obtain ⟨hsV, heV⟩ := self_odd_energy hu f
  obtain ⟨-, ⟨hn, ht⟩, -⟩ := self_odd_blocks e hm δ P V hsV heV
  have hV (i r) : V i r ∈ sphericalHarmonic 6 (2 * i + 3) := harmonicProj_mem _ _ _
  have hr (i) := self_odd_mem e hT h₀ hm (hV i)
  have hE (i) : ∀ r, E i r ∈ sphericalHarmonic 6 (2 * i + 3) := (hr i).2.1
  have hz : E 0 (Fin.last 6) = 0 := (hr 0).2.2.2.2.2.1
  have hT₀ : ∀ i, T (E 0 i) = E 0 i := (hr 0).2.2.2.1
  have hJ : J ≤ sphericalHarmonic 6 5 := inf_le_left
  have hL : ∀ ψ ∈ J, dirStep 6 4 (e (Fin.last 6)) ψ = 0 := fun _ hψ => hψ.2
  have hm₂ : v = m ^ 2 := (Real.sq_sqrt hv).symm
  have h := self_moment_four_tail e hT h₀ hm h7 hl hv' (Real.sqrt_nonneg _) hm₂ hU he horth
    P F a c E hE hz hT₀ hn ht J hJ hL ha hp ho
  refine ⟨U, hU, he, horth, F, hp, ho, hc, ?_⟩
  dsimp only at h
  rw [hc] at h
  exact h

end HarmonicMap
