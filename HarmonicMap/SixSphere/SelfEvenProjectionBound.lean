module

public import HarmonicMap.SixSphere.SelfEvenPairing
public import HarmonicMap.SixSphere.SelfEvenBound
public import HarmonicMap.SixSphere.SelfRotationMass
import HarmonicMap.SixSphere.AngularFrame

/-!
# Eliminating the even degree-four pairing

III.3C.2, `main.tex` lines 12469–12533. Combine the signed interaction
from (DE) with the one from (RE1), and bound the squared projection
using the common diagonal and the column estimates of (SN1).
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Both the square completion and the uniform operator estimate in (3C.1). -/
theorem self_even_projection_bound {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) (hs : 0 < firstHarmonicMass u)
    (hl : x (Fin.last 6) ≤ 0.10) (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    {K : ℝ} (hK : 0 < K) :
    let ℓ := x (Fin.last 6)
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let V := fun j i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    let h := fun j : ℕ => 16 * (2 * (j : ℝ) + 7) / 9
    let D := Matrix.diagonal (selfREWeight δ)
    let C := fun j => ∑ r, ⟪selfREField e D (selfREArray δ) (h j) (V j) r, V (j + 2) r⟫
    let J := (0.95 : ℝ) * (2.16 + 16 * 0.8782093 + 52.5 * 0.236708 + 2 * 2.2459176)
    let W := fun i => J * (1 - x i) + selfREWeight δ i
    let F := selfREField e (Matrix.diagonal W) (selfREArray δ) (h 2) (V 2)
    let P := ∑ r, ‖(sphericalHarmonic 6 4).starProjection (F r)‖ ^ 2
    P ≤ 293 * degreeMass u 2 ∧
      2 * (J * weightedPair u 2 + C 2) ≤ P / K + K * degreeMass u 4 := by
  intro ℓ δ V h D C J W F P
  obtain ⟨hx, h7, -⟩ := frame_facts hF hs
  have hV (j r) : V j r ∈ sphericalHarmonic 6 j := harmonicProj_mem _ _ _
  have hn (j) : degreeMass u j = ∑ i, ‖V j i‖ ^ 2 := (self_rotation_mass hu f j).symm
  constructor
  · rw [hn]
    have hh : h 2 = 16 * (2 * 2 + 7) / 9 := by norm_num [h]
    unfold P F
    rw [hh]
    exact self_even_bound e h7 (hx _) hl hv' (V 2) (hV 2)
  · have he : J * weightedPair u 2 + C 2 = ∑ r, ⟪F r, V 4 r⟫ :=
      self_even_pairing hu hF f hs (selfREWeight δ) (selfREArray δ) J (h 2)
    rw [he, hn]
    exact self_even_square F (V 4) (hV 4) hK

end HarmonicMap
