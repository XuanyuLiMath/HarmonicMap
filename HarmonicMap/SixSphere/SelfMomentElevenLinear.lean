module

public import HarmonicMap.SixSphere.SelfMomentElevenTensor
public import HarmonicMap.SixSphere.SelfMomentElevenEntries
public import HarmonicMap.SixSphere.SelfMomentElevenMean
import HarmonicMap.SixSphere.SelfMomentElevenSource
import Mathlib.Tactic.Ring

/-!
# Linear and mean terms tested against the angular quadratic

III.3E.6, `main.tex` lines 13511–13543. Apply the finite
contraction in the two singular bases. The mean is scaled
once and the first harmonic is unchanged.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Joint charge of the degree-one pairing and the quadratic rotation term. -/
theorem self_moment_eleven_linear (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (U Q J L : Fin 7 → 𝓛) (a α δ b v d : Fin 6 → ℝ) (β : ℝ)
    (hU : ∀ r : Fin 6, ⇑(U r.castSucc) =ᵐ[sphereMeasure 𝔼] fun _ => a r)
    (hL : ∀ i, ⇑(L i) =ᵐ[sphereMeasure 𝔼] fun ξ => ⟪(ξ : 𝔼), e i⟫)
    (hJ : ∀ i : Fin 6, J i.castSucc = α i • L i.castSucc)
    (hQ : ∀ r, Q r ∈ sphericalHarmonic 6 2)
    (h₀ : ∀ r, dirStep 6 1 (e (Fin.last 6)) (Q r) = 0) (hz : Q (Fin.last 6) = 0)
    {s ρ ℓ m : ℝ} (hs : 1 / 1.044 ≤ s) (hs' : s ≤ 1) (hr : 1.052 ≤ ρ)
    (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10) (hm : 0 ≤ m) (hm' : m ≤ 0.232)
    (hδ : ∑ i, δ i = 0) (hd : ∑ i, δ i ^ 2 = 7 * m ^ 2)
    (hα : ∀ i, α i ^ 2 = s * ((7 - ℓ) / 6 + δ i))
    (hv : ∀ i, v i = β * a i + 0.2 * b i) :
    let X := Real.sqrt (∑ i, b i ^ 2)
    let V := Real.sqrt (∑ i, v i ^ 2)
    let t := fun i => 0.6 * b i + 8 * v i
    let T := Real.sqrt (∑ i, t i ^ 2)
    let M := fun i => α i - ρ
    let N := ∑ i, M i ^ 2
    let cW : Fin 7 → ℝ := Fin.lastCases 0 fun i => -18 * δ i
    let R := selfREField e (Matrix.diagonal cW) (selfREArray δ) (112 / 9) U
    (∑ i, M i) = 0 → 1.86 ^ 2 * N ≤ 7 * m ^ 2 →
    (∑ i, (M i ^ 2 - N / 6) ^ 2) ≤ (1.51 * m ^ 2) ^ 2 →
    |selfMomentPair e 8 0 t d Q J + 2 * β * (∑ r, ⟪R r, Q r⟫)| ≤
      (m * (7.43 * X + 5.5 * V) + 2.1 * m ^ 2 * T) * Real.sqrt (selfOddMass Q) := by
  intro X V t T M N cW R hM hn hN
  let E := fun r i j : Fin 6 => selfEvenEntry e (Q r.castSucc) i.castSucc j.castSucc
  have he (r i j : Fin 6) : ⟪sphereMul 6 (e i.castSucc) (Q r.castSucc), L j.castSucc⟫ =
      1 / Real.sqrt (63 / 2) * E r i j := by
    rw [self_moment_eleven_entry e _ _ _ (hL j.castSucc)]
    unfold E
    ring
  obtain ⟨hsym, ht, hE⟩ := self_moment_eleven_entries e Q hQ h₀ hz
  rw [self_moment_eleven_tensor e 8 0 (1 / Real.sqrt (63 / 2)) t d α E hsym Q J
    (fun i => L i.castSucc) hz hJ he, self_moment_eleven_mean e U Q a δ β hU hz, ← hE]
  exact self_moment_eleven_source E hsym ht α δ (fun i => β * a i) b v d
    hs hs' hr hl hl' hm hm' hδ hd hα hv hM hn hN

end HarmonicMap
