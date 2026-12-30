module

public import HarmonicMap.SixSphere.SelfOCFourTrace
public import HarmonicMap.SixSphere.SelfOCFourMass
public import HarmonicMap.SixSphere.SelfAKFrame
import Mathlib.Tactic.Ring

/-!
# Resolving the angular remainder into its three matrix parts

III.5E.1 of `main.tex`. Split (OC4) after the radial shift. Only the
trace part has the coefficient 3.28. The common 0.60
charge on the full mass is shown separately.
-/

open Finset Matrix MeasureTheory Metric Set
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem oc_four_frame (M D : 𝕄) (a : ℝ) :
    ‖D - a • M‖ ^ 2 / 6 =
      (selfAKTrace D - a * selfAKTrace M) ^ 2 +
      ‖selfAKSym D - a • selfAKSym M‖ ^ 2 +
      ‖selfAKSkew D - a • selfAKSkew M‖ ^ 2 := by
  obtain ⟨A, B, C, hA, hB, hC⟩ := self_ak_frame_maps
  rw [(self_ak_frame _).2.2.2.2, ← hA, ← hB, ← hC, map_sub, map_sub, map_sub,
    map_smul, map_smul, map_smul, smul_eq_mul]

/-- (OC4) separates the trace row in (OH) from the remainder in (5F.1). -/
theorem self_oc_four_split (O E : 𝕄) {B X : Fin 6 → 𝓛}
    (hB : ∀ k, ⇑(B k) =ᵐ[σ] fun η => Matrix.toEuclideanLin O (η : 𝔽) k)
    (hX : ∀ k, ⇑(X k) =ᵐ[σ] fun η => Matrix.toEuclideanLin E (η : 𝔽) k)
    {t : ℝ} (ht : t ≠ 0) :
    let s := 1 - t ^ 2
    let L := (selfModeV 1)⁻¹ • (∑ k, degreeStep 5 0 k (B k))
    let H := ‖L‖ ^ 2
    let M := ∑ k, ‖B k‖ ^ 2
    let K := X - (1 / t) • B + t • B
    let R := (1.43 + 1.375 * t ^ 2 / s) * (M - H) +
      (3.28 + 1.175 * t ^ 2 / s) * H + 0.60 / s * (∑ k, ‖K k‖ ^ 2)
    let S := selfAKSym O
    let N := selfAKSkew O
    let U := selfAKSym E
    let V := selfAKSkew E
    let Q := (0.83 + 1.375 * t ^ 2 / s) * (‖S‖ ^ 2 + ‖N‖ ^ 2) +
      0.60 / s * (‖U - (s / t) • S‖ ^ 2 + ‖V - (s / t) • N‖ ^ 2)
    let f := selfAKTrace O
    let k := selfAKTrace E - s / t * f
    M = ‖O‖ ^ 2 / 6 ∧ (∑ i, ‖X i‖ ^ 2) = ‖E‖ ^ 2 / 6 ∧
      R = Q + 0.60 * M + (2.68 + 1.175 * t ^ 2 / s) * f ^ 2 + 0.60 / s * k ^ 2 := by
  intro s L H M K R S N U V Q f k
  have hm : M = ‖O‖ ^ 2 / 6 := (self_oc_four_mass O hB).symm
  have hh : H = selfAKTrace O ^ 2 := self_oc_four_trace O hB
  have hk : (∑ i, ‖K i‖ ^ 2) = ‖E - (s / t) • O‖ ^ 2 / 6 :=
    self_oc_four_shift O E hB hX ht
  refine ⟨hm, (self_oc_four_mass E hX).symm, ?_⟩
  unfold R Q k f U V S N
  rw [hm, hh, hk, (self_ak_frame O).2.2.2.2, oc_four_frame]
  ring

end HarmonicMap
