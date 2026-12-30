module

public import HarmonicMap.SixSphere.SelfOddEnergy
public import HarmonicMap.SixSphere.SelfOddSource
public import HarmonicMap.SixSphere.SelfOddBlocks
public import HarmonicMap.SixSphere.SelfREFour

/-!
# Even angular degrees on the matched strong target

III.3B.1–2, `main.tex` lines 12142–12259. Construct the reflection,
decompose the exact cost, and bound the strong reflection-odd
contribution including the pairing with the cubic source.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem odd_matched_lower (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {x : Fin 7 → ℝ} (hs : ∑ i, x i = 7) (hl : x (Fin.last 6) ≤ 0.10)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    {m : ℝ} (hm₀ : 0 ≤ m) (hm' : m ≤ 0.243)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 = m ^ 2)
    {P : Fin 7 → 𝓛} (hp : ∀ i, T (P i) = (if Fin.last 6 = i then (-1 : ℝ) else 1) • P i)
    (O : ℕ → Fin 7 → 𝓛) (ho : ∀ i r, O i r ∈ sphericalHarmonic 6 (2 * i + 3))
    (ht : ∀ r, T (O 0 r) = -O 0 r) (hz : O 0 (Fin.last 6) = 0)
    (hn : Summable (fun i => selfOddMass (O i)))
    (he : Summable (fun i => sphericalEigenvalue 6 (2 * i + 3) * selfOddMass (O i))) :
    let δ := fun i : Fin 6 => x i.castSucc - (7 - x (Fin.last 6)) / 6
    (1 - m) * (13.5 * selfOddMass (O 0) + 51 * selfOddMass (O 1) +
      ∑' i : ℕ, (2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) * selfOddMass (O (i + 2))) ≤
      selfOddCost e δ P O := by
  intro δ
  have h := self_odd_source_zero hp ht hz
  unfold selfOddCost
  dsimp only
  rw [h, mul_zero, sub_zero]
  exact self_re_four e hT h₀ hm hs hl hv' hm₀ hm' hv O ho ht hn he

/-- The (3A.2) odd term splits into three finite-energy blocks. The
reflection-odd strong block satisfies (RE4) with the original source. -/
theorem self_odd_matched {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α x : Fin 7 → ℝ}
    (hA : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    (hs : ∑ i, x i = 7) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let m := Real.sqrt v
    let U := fun j i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    let P := fun i => (sphericalHarmonic 6 3).starProjection
      (selfREField e (Matrix.diagonal (selfREWeight δ)) (selfREArray δ) 16 (U 1) i)
    let V := fun i => U (2 * i + 3)
    let H := fun A : ℕ → Fin 7 → 𝓛 =>
      (∀ i r, A i r ∈ sphericalHarmonic 6 (2 * i + 3)) ∧
      Summable (fun i => selfOddMass (A i)) ∧
      Summable (fun i => sphericalEigenvalue 6 (2 * i + 3) * selfOddMass (A i))
    let σ := fun i => if Fin.last 6 = i then (-1 : ℝ) else 1
    ∃ T : 𝓛 →ₗᵢ[ℝ] 𝓛, Function.Involutive T ∧ (∀ φ ∈ sphericalHarmonic 6 0, T φ = φ) ∧
      (∀ i φ, T (sphereMul 6 (e i) φ) = σ i • sphereMul 6 (e i) (T φ)) ∧
      (∀ i, T (P i) = σ i • P i) ∧
      let W := fun i => selfWeakTarget (V i)
      let E := fun i => selfRadialEven T (selfStrongTarget (V i))
      let O := fun i => selfRadialOdd T (selfStrongTarget (V i))
      H E ∧ H O ∧ H W ∧ (∀ i r, T (E i r) = E i r) ∧ (∀ i r, T (O i r) = -O i r) ∧
      selfOddCost e δ P V = selfOddCost e δ P E + selfOddCost e δ P O + selfOddCost e δ P W ∧
      (1 - m) * (13.5 * selfOddMass (O 0) + 51 * selfOddMass (O 1) +
        ∑' i : ℕ, (2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) * selfOddMass (O (i + 2))) ≤
        selfOddCost e δ P O := by
  intro ℓ v δ m U P V H σ
  obtain ⟨T, hT, h₀, hm, hp⟩ := self_odd_source hu hA (selfREWeight δ) (selfREArray δ)
  refine ⟨T, hT, h₀, hm, hp, ?_⟩
  intro W E O
  obtain ⟨hsV, heV⟩ := self_odd_energy hu f
  obtain ⟨hc, he, ho, hw⟩ := self_odd_blocks e hm δ P V hsV heV
  have hV (i r) : V i r ∈ sphericalHarmonic 6 (2 * i + 3) := harmonicProj_mem _ _ _
  have hr (i) := self_odd_mem e hT h₀ hm (hV i)
  have hO (i) : ∀ r, O i r ∈ sphericalHarmonic 6 (2 * i + 3) := (hr i).2.2.1
  have ht (i) : ∀ r, T (O i r) = -O i r := (hr i).2.2.2.2.1
  have hz : O 0 (Fin.last 6) = 0 := (hr 0).2.2.2.2.2.2
  have hm' : m ≤ 0.243 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, hv'.le.trans (by norm_num)⟩
  refine ⟨⟨fun i => (hr i).2.1, he⟩, ⟨hO, ho⟩, ⟨fun i => (hr i).1, hw⟩,
    fun i => (hr i).2.2.2.1, ht, hc, ?_⟩
  exact odd_matched_lower e hT h₀ hm hs hl hv' (Real.sqrt_nonneg _) hm'
    (Real.sq_sqrt hv).symm hp O hO (ht 0) hz ho.1 ho.2

end HarmonicMap
