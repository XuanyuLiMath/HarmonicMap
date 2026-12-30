module

public import HarmonicMap.SixSphere.SelfREEight
public import HarmonicMap.SixSphere.SelfEvenZero
public import HarmonicMap.SixSphere.SelfMomentTwoReduction
public import HarmonicMap.SixSphere.SelfEvenProjectionBound
import HarmonicMap.SixSphere.AngularFrame

/-!
# The moment comparison on smooth links

III.3E.2, `main.tex` lines 13134–13176. Use the adjusted
fourth projection and the same signed degree-zero coupling.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)
local notation "μ" => sphereMeasure 𝔼

/-- The even series before the split into target components. -/
theorem self_moment_two_series {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (hs : 0 < firstHarmonicMass u)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hl : x (Fin.last 6) ≤ 0.10) (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    {H : ℝ} (hH : 0.9045 ≤ H) (hH' : H ≤ 0.995) (θ U : ℝ) (hU : 0 ≤ U) :
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let Ξ := fun ξ : 𝔼 => 11.5 * (⟪ξ, e (Fin.last 6)⟫ ^ 2 - 1 / 7) -
      18 * ∑ i : Fin 6, δ i * ⟪ξ, e i.castSucc⟫ ^ 2
    let M := fun j => ∫ ξ, Ξ ξ * ‖harmonicPart u j ξ‖ ^ 2 ∂μ
    let V := fun j i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    let h := fun j : ℕ => 16 * (2 * (j : ℝ) + 7) / 9
    let D := Matrix.diagonal (selfREWeight δ)
    let C := fun j => ∑ r, ⟪selfREField e D (selfREArray δ) (h j) (V j) r, V (j + 2) r⟫
    let J := (0.95 : ℝ) * (2.16 + 16 * 0.8782093 + 52.5 * 0.236708 + 2 * 2.2459176)
    let W := fun i => J * (1 - x i) + selfREWeight δ i
    let F := selfREField e (Matrix.diagonal W) (selfREArray δ) (h 2) (V 2)
    let P := ∑ r, ‖(sphericalHarmonic 6 4).starProjection (F r)‖ ^ 2
    let n := degreeMass u
    let m := Real.sqrt v
    selfMomentTail m n +
      (9.8563 * n 2 + 12.293 * (θ * n 2 - U) + 14.295 * U -
        M 2 - (0.60 + 0.82 * m) * (P / (27.636 + 20.5 * m))) - 2 * C 0 ≤
      8 * n 2 + (∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 4) - 6) * n (2 * i + 4)) +
        1.9 * selfDECost H θ U (weightedPair u 2) n
        - (∑' i : ℕ, M (2 * i)) - 2 * (∑' i : ℕ, C (2 * i)) := by
  intro ℓ v δ Ξ M V h D C J W F P n m
  have h7 := (frame_facts hF hs).2.1
  have hd := (self_re_spread h7 hl hv').1
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  have hk : 0 < 22.8 * H + 4.95 + 20.5 * m := by linarith only [hH, hm]
  have hm' : m ≤ 0.243 := Real.sqrt_le_iff.mpr ⟨by norm_num, hv'.le.trans (by norm_num)⟩
  have hθ : 0 < 0.60 + 0.82 * m := by positivity
  obtain ⟨-, se, -⟩ := degreeMass_sums hu
  obtain ⟨sM, sC, -⟩ := self_re_one hu hharm hF f hs hl hv'
  obtain ⟨hp, hc⟩ := self_even_projection_bound hu hF f hs hl hv' (div_pos hk hθ)
  exact self_moment_two_reduction H m θ U (weightedPair u 2) P hH hH' hm hm'
    (degreeMass_nonneg u) se.summable
    hU sM sC (self_even_zero hu e hd) hp hc
    (self_re_eight hu hharm hF f hs hv hl hv' hH)

end HarmonicMap
