module

public import HarmonicMap.SixSphere.SelfEvenApplied
public import HarmonicMap.SixSphere.SelfEvenDiagonalMass
public import HarmonicMap.SixSphere.SelfEvenMixedOff
public import HarmonicMap.SixSphere.SelfEvenTheta
public import HarmonicMap.Defs.SelfOdd
import HarmonicMap.SixSphere.SelfRotationMass
import HarmonicMap.SixSphere.SelfRESpread
import HarmonicMap.SixSphere.AngularFrame

/-!
# Matched quadratic entries in the even comparison

III.3C.1–2, `main.tex` lines 12429–12525, (RE8) and (3C.1).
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
theorem self_even_matched {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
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
    let J := (0.95 : ℝ) * (2.16 + 16 * 0.8782093 + 52.5 * 0.236708 + 2 * 2.2459176)
    let W := fun i => J * (1 - x i) + selfREWeight δ i
    let F := selfREField e (Matrix.diagonal W) (selfREArray δ) (h 2) (V 2)
    let P := ∑ r, ‖(sphericalHarmonic 6 4).starProjection (F r)‖ ^ 2
    let H := selfDEHeight Y.z Y.w (spread x)
    let U := 2 / 63 * ∑ α, ∑ i, x i * ∑ j ∈ univ.erase i, ⟪R α (e i), e j⟫ ^ 2
    let n := degreeMass u
    let m := Real.sqrt v
    let T := fun r => selfEvenEntry e (V 2 r)
    let Θ := ∑ r, ∑ i, x i * ∑ j, T r i j ^ 2
    let Θoff := ∑ r, ∑ i, x i * ∑ j ∈ univ.erase i, T r i j ^ 2
    let A := ∑ r, 4 / 11 * ∑ i, selfREWeight δ i * ∑ j, T r i j ^ 2
    (1 - m) * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 4) * n (2 * i + 4)) +
      (9.8563 * selfOddMass (V 2) + 12.293 * (Θ - Θoff) + 14.295 * Θoff -
        A - P / (27.636 + 20.5 * m)) - 2 * C 0 ≤
      8 * n 2 + (∑' i : ℕ, (sphericalEigenvalue 6 (2 * i + 4) - 6) * n (2 * i + 4)) +
        1.9 * selfDECost H Y.θ U (weightedPair u 2) n
        - (∑' i : ℕ, M (2 * i)) - 2 * (∑' i : ℕ, C (2 * i)) := by
  intro Y ℓ v δ Ξ M V h D C J W F P H U n m T Θ Θoff A
  have hu' := hu.toIsSmoothLink
  have hδ : ∑ i, δ i = 0 := (self_re_spread (frame_facts hF hs).2.1 hl hv').1
  have hn : selfOddMass (V 2) = n 2 := self_rotation_mass hu' f 2
  have hΘ : Y.θ * n 2 = Θ := self_even_theta hu' hF hs ht f
  have hU : U = Θoff := self_even_mixed_off hu' e f x hR
  have hA : M 2 = A := self_even_diagonal_mass hu' e f hδ
  rw [hn, ← hΘ, ← hU, ← hA]
  exact self_even_applied hu hF f hs ht hd hz' hv hl hv' hw R

end HarmonicMap
