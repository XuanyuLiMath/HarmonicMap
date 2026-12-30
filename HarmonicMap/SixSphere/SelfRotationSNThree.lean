module

public import HarmonicMap.SixSphere.SelfRotationWeighted
public import HarmonicMap.SixSphere.SelfRotationNorm
public import HarmonicMap.SixSphere.SelfRotationArray
public import HarmonicMap.SixSphere.SelfRotationEdgeBound

/-!
# Quadratic to quartic pairing on the first six axes

III.1.18, `main.tex` lines 8655–8672 and 8760–8818. Normalize
the six-axis weights and use the estimates from (G11). Division
by zero makes every coefficient zero at vanishing spread.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- **(SN3)** at any positive lower bound `m` for the sixth axis.
The initial comparison uses `m = 0.53`. -/
theorem self_rotation_sn_three {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hd : spread x ≤ 0.25)
    (h₆ : 0.53 ≤ x 5) (hX : x 0 ≤ 1.89) (hl : x (Fin.last 6) ≤ 0.16)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.088)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) {m : ℝ} (hm : 0 < m) (hm' : m ≤ x 5) :
    let w := fun i h => if i = Fin.last 6 ∨ h = Fin.last 6 then (0 : ℝ)
      else (x i - x h) * Real.sqrt (4 * x i * x h / (x i + x h) ^ 2)
    let A := ∑ i, ∑ h ∈ Ioi i, w i h ^ 2
    let b := fun i h => w i h / Real.sqrt A
    let P := fun (j : ℕ) i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    let N := Real.sqrt 63 * ∑ i, ∑ h, b i h *
      ⟪sphereMul 6 (e h) (sphereMul 6 (e i) (P 2 i)), P 4 h⟫
    let θ := (sixHarmonics u x).θ
    |N| ^ 2 ≤ 378 / (143 * 6) * (1 + 2 * θ / m + 1.33 * (θ - 0.135)) *
      degreeMass u 2 * degreeMass u 4 := by
  intro w A b P N θ
  obtain ⟨hx, -, hsum⟩ := frame_weights hF hs
  obtain ⟨hw, hw₇, hw', hA, -⟩ := self_rotation_norm hsum hF.antitone (hx _) hl h₆ hX
  obtain ⟨-, hb, hb₇, -, hb', -⟩ := self_rotation_array w hw hw₇
  exact self_rotation_weighted hu hF hs ht hd h₆ f hm hm' hb hb' hb₇
    (self_rotation_edge_bound hsum hl hv hw hw₇ hw' hA)

end HarmonicMap
