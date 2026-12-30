module

public import HarmonicMap.SixSphere.SelfRESeven
public import HarmonicMap.SixSphere.SelfOddBlocks
public import HarmonicMap.SixSphere.SelfOddEnergy

/-!
# The weak reserve in the singular frame

III.3B.4, `main.tex` lines 12372–12422. The cubic source is the
one used by the signed comparison. The frame gives its exact scale
even when the last singular value vanishes.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼
local notation "L" => Fin.last 6

/-- **(RE7)** for the harmonic projections of the smooth link, using
the reflection and source parity supplied by `self_odd_matched`. -/
theorem self_re_seven_matched {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α x : Fin 7 → ℝ}
    (hA : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    (hα : ∀ i, α i ^ 2 = firstHarmonicMass u * x i)
    {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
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
    let φ := V 0 L
    let E := (2 : ℝ)⁻¹ • (φ + T φ)
    let O := (2 : ℝ)⁻¹ • (φ - T φ)
    let Z := (∫ ξ, selfZonal 3 ⟪(ξ : 𝔼), e L⟫ * φ ξ ∂μ) ^ 2
    let A := 12 * ‖E‖ ^ 2 + 6 * (1 - m) * ‖O‖ ^ 2 + 6 * m * Z
    let W := fun i => selfWeakTarget (V i)
    T (P L) = -P L →
    A + 0.671 * (34 * selfOddMass (W 1) + ∑' i : ℕ,
      (2.33 * sphericalEigenvalue 6 (2 * i + 7) - 47.78) * selfOddMass (W (i + 2))) -
        firstHarmonicMass u * ℓ * (0.0957 + v) ≤ selfOddCost e δ P W := by
  intro ℓ v δ m U P V φ E O Z A W hP
  obtain ⟨h₁, h₂, hb, hd, -⟩ := self_re_spread hs hl hv'
  have hv₂ : m ^ 2 = v := Real.sq_sqrt hv
  have hm' : m ^ 2 < 0.059 := hv₂.trans_lt hv'
  have hd₂ : ∑ i, δ i ^ 2 = 7 * m ^ 2 := by rw [hv₂]; exact h₂
  have hb₂ : ∀ i, δ i ^ 2 ≤ 35 * m ^ 2 / 6 := by rw [hv₂]; exact hb
  obtain ⟨hsV, heV⟩ := self_odd_energy hu f
  obtain ⟨-, -, -, hn, he⟩ := self_odd_blocks e hm δ P V hsV heV
  have hV (i r) : V i r ∈ sphericalHarmonic 6 (2 * i + 3) := harmonicProj_mem _ _ _
  have hw (i) := (self_odd_mem e hT h₀ hm (hV i)).1
  have hr := self_re_seven e hT h₀ hm h₁ (Real.sqrt_nonneg v) hm' hd₂ hb₂ hd P
    (self_re_weak hu hA h₁ h₂).1 hP V hw hn he
  dsimp only at hr
  rw [hα, hv₂] at hr
  exact hr

end HarmonicMap
