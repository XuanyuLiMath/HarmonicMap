module

public import HarmonicMap.SixSphere.SelfRotationEstimates
public import HarmonicMap.SixSphere.SelfG12OddCost
public import HarmonicMap.SixSphere.SelfG12Pairs
import HarmonicMap.SixSphere.EvenSums

/-!
# The odd part of the rotation error

III.1.20, `main.tex` lines 9008–9022. Complete a square against
.400 of the odd excess. Retain the constant mode and the even
series separately for the mixed mean and adjacency estimates.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

private theorem g_twelve_rotation_scalar {v R e r N J Y : ℝ}
    (hv : 0 ≤ v) (hv' : v ≤ 0.088) (hR : 0 ≤ R) (hR' : R ≤ 1)
    (he : 0 ≤ e) (hr : 0 ≤ r) (hN : 0 ≤ N) (hJ : 0 ≤ J)
    (h : Y ≤ N + J + Real.sqrt (14 / 1755 * r * (1 + 6 * e))) :
    0.62 * Real.sqrt (54 * v * R) * Y ≤
      1.353 * (N + J) + 0.400 * r + 0.104 * v + 0.055 * e := by
  have hc : 0.62 * Real.sqrt (54 * v * R) ≤ 1.353 := by
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ 54 * v * R)
    have hle := mul_le_of_le_one_right hv hR'
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, hsq]
    linarith only [hv', hle]
  linarith only [mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ 0.62 * Real.sqrt (54 * v * R)),
    mul_le_mul_of_nonneg_right hc (add_nonneg hN hJ),
    self_g_twelve_odd_cost hv hv' hR hR' he hr]

/-- The part of (LE) paid by odd degrees, with the even series retained. -/
theorem self_g_twelve_rotation {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (hX : x 0 ≤ 1.89) (h₆ : 0.53 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.16) (hd : spread x ≤ 0.25)
    (hv : 0.059 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.088) :
    let D := sixHarmonics u x
    let v := spread x - (1 - x (Fin.last 6)) ^ 2 / 6
    let z := fun i : Fin 6 => x i.castSucc
    let R := fun i j => 4 * z i * z j / (z i + z j) ^ 2
    let W := fun i j => (z i - z j) ^ 2
    let avg := fun f : Fin 6 → Fin 6 → ℝ => (∑ i, ∑ j ∈ Ioi i, W i j * f i j) / (42 * v)
    let w := fun i h => if i = Fin.last 6 ∨ h = Fin.last 6 then (0 : ℝ)
      else (x i - x h) * Real.sqrt (4 * x i * x h / (x i + x h) ^ 2)
    let A := ∑ i, ∑ h ∈ Ioi i, w i h ^ 2
    let b := fun i h => w i h / Real.sqrt A
    let P := fun (j : ℕ) i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    let N' := fun j => Real.sqrt 63 * ∑ i, ∑ h, b i h *
      ⟪sphereMul 6 (e h) (sphereMul 6 (e i) (P j i)), P (j + 2) h⟫
    let F := fun j : ℕ => (4 * (j : ℝ) + 14) * |N' j| / (18 * D.t)
    0.62 * Real.sqrt (54 * v * avg R) * (|N' 1| / D.t) ≤
      1.353 * (7 * |N' 0| / (9 * D.t) + (∑' i, F (2 * i + 2))) +
        0.400 * D.rOdd + 0.104 * v + 0.055 * D.eStar := by
  intro D v z R W avg w A b P N' F
  obtain ⟨hx, -, hsum⟩ := frame_weights hF hs
  obtain ⟨hR, hR', -⟩ := self_g_twelve_pairs hF.antitone hsum hX h₆ (hx _) hl hd hv hv'
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have he : 0 ≤ D.eStar := div_nonneg (sq_nonneg _) ht0.le
  have hr : 0 ≤ D.rOdd := by
    apply tsum_nonneg
    intro i
    apply mul_nonneg
    · exact sub_nonneg.mpr (le_trans (by norm_num) (sphericalEigenvalue_six_ge (by omega)))
    · rw [sixHarmonics_q (show 2 * i + 5 ≠ 1 by omega)]
      exact div_nonneg (degreeMass_nonneg _ _) ht0.le
  have hF₀ (i : ℕ) : 0 ≤ F (2 * i + 2) := by unfold F; positivity
  exact g_twelve_rotation_scalar (le_trans (by norm_num) hv) hv'
    (le_trans (by norm_num) hR) hR' he hr (by positivity) (tsum_nonneg hF₀)
    (self_rotation_estimates hu hharm hF hs ht hd h₆ hX hl hv' f).2.2.1

end HarmonicMap
