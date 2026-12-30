module

public import HarmonicMap.SixSphere.SelfMomentTwoSeries
public import HarmonicMap.SixSphere.SelfMomentTwoFormEq
public import HarmonicMap.SixSphere.SelfDEHeight
public import HarmonicMap.SixSphere.SelfEvenDiagonalMass
public import HarmonicMap.SixSphere.SelfEvenMixedOff
public import HarmonicMap.SixSphere.SelfEvenTheta
public import HarmonicMap.Defs.SelfOdd
import HarmonicMap.SixSphere.SelfRotationMass
import HarmonicMap.SixSphere.SelfRESpread
import HarmonicMap.SixSphere.AngularFrame
import HarmonicMap.SixSphere.SpreadBasic

/-!
# Matched quadratic entries in the even comparison

III.3E.2, `main.tex` lines 13134–13176, (M.2).
Evaluate the full and off-diagonal masses and the diagonal multiplier
in the target frame of the rotation pairing. The comparison on the
right uses the same quadratic split as the odd estimates.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼

/-- The even comparison with the degree-two terms in normalized matrix entries. -/
theorem self_moment_two_matched {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (hs : 0 < firstHarmonicMass u)
    (ht : 6 < linkEnergy u) (hd : spread x ≤ 0.226)
    (hz' : (sixHarmonics u x).z < 0.388)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hl : x (Fin.last 6) ≤ 0.10) (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (hw : (sixHarmonics u x).w + 0.29 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
      + 0.060 * x (Fin.last 6) ≤ 0.044)
    {R : Fin 7 → 𝔼 →L[ℝ] 𝔼} {g : Fin 7 → 𝔼 → ℝ}
    (hR : ∀ α, QuadraticSplit (fun ξ => evenPart u ξ α) (sphereAverage u α) (R α) (g α)) :
    let Y := sixHarmonics u x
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
    let H := selfDEHeight Y.z Y.w (spread x)
    let U := 2 / 63 * ∑ α, ∑ i, x i * ∑ j ∈ univ.erase i, ⟪R α (e i), e j⟫ ^ 2
    let n := degreeMass u
    let m := Real.sqrt v
    selfMomentTail m n + selfMomentForm e x (V 2) - 2 * C 0 ≤
      8 * n 2 + (∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 4) - 6) * n (2 * i + 4)) +
        1.9 * selfDECost H Y.θ U (weightedPair u 2) n
        - (∑' i : ℕ, M (2 * i)) - 2 * (∑' i : ℕ, C (2 * i)) := by
  intro Y ℓ v δ Ξ M V h D C H U n m
  let T := fun r => selfEvenEntry e (V 2 r)
  let Θ := ∑ r, ∑ i, x i * ∑ j, T r i j ^ 2
  let Θoff := ∑ r, ∑ i, x i * ∑ j ∈ univ.erase i, T r i j ^ 2
  let A := ∑ r, 4 / 11 * ∑ i, selfREWeight δ i * ∑ j, T r i j ^ 2
  have hu' := hu.toIsSmoothLink
  have hδ : ∑ i, δ i = 0 := (self_re_spread (frame_facts hF hs).2.1 hl hv').1
  have hn : selfOddMass (V 2) = n 2 := self_rotation_mass hu' f 2
  have hΘ : Y.θ * n 2 = Θ := self_even_theta hu' hF hs ht f
  have hU : U = Θoff := self_even_mixed_off hu' e f x hR
  have hA : M 2 = A := self_even_diagonal_mass hu' e f hδ
  let J := (0.95 : ℝ) * (2.16 + 16 * 0.8782093 + 52.5 * 0.236708 + 2 * 2.2459176)
  let W := fun i => J * (1 - x i) + selfREWeight δ i
  let F := selfREField e (Matrix.diagonal W) (selfREArray δ) (h 2) (V 2)
  let P := ∑ r, ‖(sphericalHarmonic 6 4).starProjection (F r)‖ ^ 2
  have hform : selfMomentForm e x (V 2) =
      9.8563 * selfOddMass (V 2) + 12.293 * (Θ - Θoff) + 14.295 * Θoff -
        A - (0.60 + 0.82 * m) * (P / (27.636 + 20.5 * m)) :=
    self_moment_two_form_eq e x (V 2)
  rw [hform, hn, ← hΘ, ← hU, ← hA]
  have hs₀ : 0 < Y.s := hs
  have ht₀ : 0 < Y.t := sub_pos.mpr ht
  have hz : 0 < Y.z := div_pos ht₀ hs₀
  obtain ⟨hx, -, -⟩ := frame_facts hF hs₀
  have hℓ : 0 ≤ ℓ := hx _
  have hw₁ : Y.w ≤ 0.044 := by linarith only [hℓ, hv, hw]
  obtain ⟨hfull, -, -, h₁, hn⟩ := degreeMass_sums hu.toIsSmoothLink
  have hs₁ : Y.s ≤ 1 := h₁.ge.trans (le_hasSum hfull 1 fun j _ => hn j)
  have hw₀ : 0 ≤ Y.w := div_nonneg (sub_nonneg.mpr hs₁) hs₀.le
  have hH : 0.9045 < H ∧ H < 0.995 := by
    simpa only [H, selfDEHeight, mul_zero, zero_div, add_zero] using
      self_de_height hz.le hz'.le hw₀ hw₁ (spread_nonneg x) hd
  have hU₀ : 0 ≤ U := by
    exact mul_nonneg (by norm_num) (sum_nonneg fun α _ => sum_nonneg fun i _ =>
      mul_nonneg (hx i) (sum_nonneg fun j _ => sq_nonneg _))
  exact self_moment_two_series hu.toIsSmoothLink hu.harmonic hF f hs hv hl hv'
    hH.1.le hH.2.le Y.θ U hU₀

end HarmonicMap
