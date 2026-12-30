module

public import HarmonicMap.SixSphere.SelfRotationEstimates
public import HarmonicMap.SixSphere.SelfG19Pairs
import HarmonicMap.SixSphere.EvenSums

/-!
# Odd rotation cost in the joint estimate

III.1.27, `main.tex` lines 10253–10283. Spending .40 of the odd
excess retains the six-axis ratio in the remaining rotation cost.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

/-- The odd rotation cost, including zero odd mass and zero spread. -/
theorem self_g_nineteen_odd_cost {v R e r : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 0.059)
    (hR : 0 ≤ R) (hR' : R ≤ 1) (he : 0 ≤ e) (hr : 0 ≤ r) :
    0.50 * Real.sqrt (54 * v * R) * Real.sqrt (14 / 1755 * r * (1 + 6 * e)) ≤
      0.40 * r + 0.0675 * R * v + 0.032 * e := by
  have h : 0 ≤ R * v * r * (1 + 6 * e) := by positivity
  calc
    _ ≤ 0.40 * r + 0.0675 * R * v * (1 + 6 * e) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      linarith only [sq_nonneg (0.40 * r - 0.0675 * R * v * (1 + 6 * e)), h]
    _ ≤ _ := by
      have hRv : R * v ≤ 0.059 := (mul_le_of_le_one_left hv hR').trans hv'
      linarith only [mul_le_mul_of_nonneg_right hRv he, he]

private theorem g_nineteen_rotation_scalar {v R e r N J Y : ℝ}
    (hv : 0 ≤ v) (hv' : v ≤ 0.059) (hR : 0 ≤ R) (hR' : R ≤ 1)
    (he : 0 ≤ e) (hr : 0 ≤ r) (hN : 0 ≤ N) (hJ : 0 ≤ J)
    (h : Y ≤ N + J + Real.sqrt (14 / 1755 * r * (1 + 6 * e))) :
    0.50 * Real.sqrt (54 * v * R) * Y ≤
      0.893 * (N + Real.sqrt (v / 0.059) * J) + 0.40 * r + 0.0675 * R * v + 0.032 * e := by
  have hc : 0.50 * Real.sqrt (54 * v * R) ≤ 0.893 := by
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ 54 * v * R)
    have hle := mul_le_of_le_one_right hv hR'
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, hsq]
    linarith only [hv', hle]
  have hc' : 0.50 * Real.sqrt (54 * v * R) ≤ 0.893 * Real.sqrt (v / 0.059) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    rw [← mul_div_assoc, le_div_iff₀ (by norm_num)]
    linarith only [mul_le_of_le_one_right hv hR', hv]
  linarith only [mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ 0.50 * Real.sqrt (54 * v * R)),
    mul_le_mul_of_nonneg_right hc hN, mul_le_mul_of_nonneg_right hc' hJ,
    self_g_nineteen_odd_cost hv hv' hR hR' he hr]

/-- The part of (LE) paid by odd degrees, with the even series retained. -/
theorem self_g_nineteen_rotation {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (hX : x 0 ≤ 1.754) (h₆ : 0.563 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.10) (hd : spread x ≤ 0.226)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059) :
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
    0.50 * Real.sqrt (54 * v * avg R) * (|N' 1| / D.t) ≤
      0.893 * (7 * |N' 0| / (9 * D.t) +
      Real.sqrt (v / 0.059) * (∑' i, F (2 * i + 2))) +
        0.40 * D.rOdd + 0.0675 * avg R * v + 0.032 * D.eStar := by
  intro D v z R W avg w A b P N' F
  obtain ⟨hx, -, hsum⟩ := frame_weights hF hs
  have hR : 0 ≤ avg R ∧ avg R ≤ 1 := by
    rcases hv.eq_or_lt with h | h
    · have h0 : v = 0 := h.symm
      simp [avg, h0]
    · obtain ⟨h1, h2⟩ := (self_g_nineteen_pairs hF.antitone hsum hX h₆
        (hx _) hl hd hv hv').1 h
      exact ⟨le_trans (by linarith only [hv']) h1, h2⟩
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
  exact g_nineteen_rotation_scalar hv hv'
    hR.1 hR.2 he hr (by positivity) (tsum_nonneg hF₀)
    (self_rotation_estimates hu hharm hF hs ht (hd.trans (by norm_num))
      (le_trans (by norm_num) h₆) (hX.trans (by norm_num)) (hl.trans (by norm_num))
      (hv'.trans (by norm_num)) f).2.2.1

end HarmonicMap
