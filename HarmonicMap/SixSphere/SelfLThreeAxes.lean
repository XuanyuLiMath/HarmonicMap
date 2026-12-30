module

public import HarmonicMap.SixSphere.SelfLThreeTrial
public import HarmonicMap.SixSphere.SelfLThreeLast
public import HarmonicMap.SixSphere.SelfLThreeTwo
public import HarmonicMap.SixSphere.SelfLThreePairs
import HarmonicMap.SixSphere.AngularFrame

/-!
# The last two axes at spread at least one quarter

III.1.15, `main.tex` lines 8080–8118. Eliminate the single-axis and
two-axis alternatives in (L3), leaving the range for the centered trial.
-/

open Finset

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem l_three_last_exclude {l d R : ℝ} (hd : 0.25 ≤ d)
    (hl : 0.20 ≤ l) (hl' : l ≤ 0.72) (h₁ : 0.34 ≤ R)
    (h₂ : 5 / 14 ≤ l → 0.53 ≤ R) (h₃ : 0.60 ≤ l → 0.73 ≤ R) :
    let p := min 0.14 (0.05 / l)
    let f := (1 - l) * (1.14 + 0.176 / (1 + l))
    let Y := 0.073 * d * R + 0.575 * (l * p) ^ 2 + l * p * (f - (1.731 + 1.731 * l) * p)
    Y < 0.0227 ∧ (0.0067 ≤ 0.230 * (l * p) - 1.13 * (l * p ^ 2) → Y < 0.0206) → False := by
  intro p f Y h
  have hR : 0 ≤ R := le_trans (by norm_num) h₁
  obtain ⟨hlo, hmid, hhi⟩ := self_l_three_last hl hl'
  have h0 : Y < 0.0227 := h.1
  have hdR := mul_le_mul_of_nonneg_right hd hR
  rcases le_total l (5 / 14) with ha | ha
  · have ha' : 0.020 ≤ l * p * (f - (1.731 + 1.156 * l) * p) := hlo ha
    unfold Y at h0
    linarith only [h0, ha', hdR, h₁]
  rcases le_total l 0.60 with hb | hb
  · have hb' : 0.0148 ≤ l * p * (f - (1.731 + 1.156 * l) * p) := hmid ha hb
    unfold Y at h0
    linarith only [h0, hb', hdR, h₂ ha]
  have hf : 0.0084 ≤ l * p * (f - (1.731 + 1.156 * l) * p) := (hhi hb).1
  have h1 := h.2 (hhi hb).2
  unfold Y at h1
  linarith only [h1, hf, hdR, h₃ hb]

/-- The two necessary axis restrictions before the centered variation in (G8). -/
theorem self_l_three_axes {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hs : 0.932 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 0.50)
    (hd : spread x ≤ 0.30) (hz' : (sixHarmonics u x).z < 0.44)
    (he' : (sixHarmonics u x).eStar < 0.065)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hw0 : (sixHarmonics u x).w < 0.0725) (hX : x 0 < 1.89)
    (hd₀ : 0.25 ≤ spread x) :
    x (Fin.last 6) < 0.20 ∧ 0.45 ≤ x 5 := by
  obtain ⟨hx, hsum, -⟩ := frame_facts hF (lt_trans (by norm_num) hs)
  obtain ⟨hl, h₁, h₂, h₃, hR⟩ :=
    self_l_three_pairs hx hsum hF.antitone hX.le hd₀ hd
  have htst := self_l_three_trial hu hF hA hs ht ht' hZ hd hz' he' hze hw0 hX hd₀
  have hl' : x (Fin.last 6) < 0.20 := by
    by_contra! h
    have hsum₁ : ∑ i ∈ Ici (Fin.last 6), x i = x (Fin.last 6) := by
      have hc : Ici (Fin.last 6) = {Fin.last 6} := by decide
      rw [hc, sum_singleton]
    have hb : 0 < ∑ i ∈ Ici (Fin.last 6), x i := by
      rw [hsum₁]
      linarith only [h]
    have hg := htst (Fin.last 6) le_rfl (hl.trans (by norm_num)) hb
      (A := 1.731) (B := 1.13) (C := 0.575) (Or.inr ⟨rfl, rfl, rfl, rfl⟩)
    rw [hsum₁] at hg
    exact l_three_last_exclude hd₀ h hl (h₁ h) h₂ h₃ hg
  refine ⟨hl', ?_⟩
  by_contra! h
  have hc : Ici (5 : Fin 7) = {5, Fin.last 6} := by decide
  have hsum₂ : ∑ i ∈ Ici (5 : Fin 7), x i = x 5 + x (Fin.last 6) := by
    rw [hc, sum_insert (by decide), sum_singleton]
  have hb := self_l_three_small_pair hsum hd
  have hb₀ : 0 < ∑ i ∈ Ici (5 : Fin 7), x i := by rw [hsum₂]; linarith only [hb]
  have hb' : x 5 + x (Fin.last 6) ≤ 0.65 := by linarith only [h, hl']
  have hw : x 5 ≤ min (x 5 + x (Fin.last 6)) 0.45 :=
    le_min (le_add_of_nonneg_right (hx _)) h.le
  have hg := htst 5 hw ((min_le_right _ _).trans (by norm_num)) hb₀
    (A := 1.631) (B := 1.435) (C := 0.476) (Or.inl ⟨rfl, rfl, rfl⟩)
  rw [hsum₂] at hg
  have h2 := self_l_three_two hb hb'
  have hr : 0 ≤ pairRatio x := le_trans (by norm_num) hR
  have hy := hg.1
  dsimp only at h2
  linarith only [h2, hy, hR, mul_le_mul_of_nonneg_right hd₀ hr]

end HarmonicMap
