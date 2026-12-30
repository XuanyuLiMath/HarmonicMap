module

public import HarmonicMap.SixSphere.SelfMBTrial
public import HarmonicMap.SixSphere.SelfMBOneScalar
public import HarmonicMap.SixSphere.SelfG15
import HarmonicMap.SixSphere.EvenSums
import HarmonicMap.SixSphere.AngularFrame

/-!
# Joint mean and displacement bound (MB1)

III.1.25, `main.tex` lines 10039–10086. The input (G15b) comes
from (J9) on this frame. The angular estimate uses (TH2) only when
the quadratic mass is positive.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- The comparison (MB1), retaining all higher even mass. -/
theorem self_mb_one {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0.938 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (hα : ∀ i, 0 ≤ α i) (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hA' : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    (hX : x 0 ≤ 1.754) (h₆ : 0.563 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.10) (hd : spread x ≤ 0.226)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059)
    (hZ : (sixHarmonics u x).Z₀ < 0.448)
    (hz' : (sixHarmonics u x).z < 0.388)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hw0 : (sixHarmonics u x).w < 0.044) :
    let D := sixHarmonics u x
    let z := D.z
    let d := spread x
    let ℓ := x (Fin.last 6)
    let v := d - (1 - ℓ) ^ 2 / 6
    let q := D.q 2
    let U := D.U
    let E := D.eStar
    let r := D.rOdd
    let Q := z * q
    let B := z * E
    let W := z * U
    (-0.467 * v + 0.202 * ℓ + 0.50 * (z * q) + 2 * (z * U) + 3.7 * (z * E) +
      0.70 * z * r ≤ (2.67335 + 0.0141 * z - 2.72 / (1 - 0.2407 * z)) * z + 0.096084) →
    0.43 * v + 0.063 * ℓ + (1.32 - 1.154 * Real.sqrt v - 0.98 * v + 2.41 * ℓ) * Q +
      (11.36 - 23.60 * Q + 12.98 * B) * B + 1.12 * W - 0.334 * Q ^ 2 -
      2.35 * Real.sqrt (B * (Q + W)) < 0.03856 := by
  intro D z d ℓ v q U E r Q B W hb
  have hs0 : 0 < firstHarmonicMass u := lt_trans (by norm_num) hs
  obtain ⟨hx, -, -⟩ := frame_facts hF hs0
  obtain ⟨-, -, -, hq, hr⟩ := even_degree_identity (x := x) hu.toIsSmoothLink hs0 ht
  have he : 0 ≤ E := div_nonneg (sq_nonneg _) (sub_pos.mpr ht).le
  have hθ := self_g_fifteen_theta_two hF hs0 ht hl hv hv'
  have hj := self_mb_trial hu hF hs ht hα hA hA' hX h₆ hl hd hv hv' hZ hz' hze hw0
  exact self_mb_one_scalar (div_pos (sub_pos.mpr ht) hs0) hz'.le (spread_nonneg x)
    (hx _) hl rfl hv (hq 2) he hr hθ hb hj

end HarmonicMap
