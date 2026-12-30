module

public import HarmonicMap.SixSphere.SelfFINorm
public import HarmonicMap.SixSphere.SelfFIAlignment
public import HarmonicMap.SixSphere.SelfREMatched
import HarmonicMap.SixSphere.AngularFrame
import HarmonicMap.SixSphere.DegreeSums

/-!
# The signed cubic estimates in the link frame

III.3D.1, `main.tex` lines 12894–12994. Use the same normalized
strong amplitudes as in the shifted cubic in (RE11). The estimates
return both the signed cubic norm bound and the direction estimate.
-/

open Finset

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- Stated once for its uses here and in `SelfOAFrame`. -/
theorem self_fi_three_variance {n V s p : ℝ} (hs : 0 < s) (hn : n = 7 * V / s)
    (hV : V = 7 * (75 * Real.pi / 256) ^ 2 / 6 * (6.85 * p / 52) ^ 2) :
    s * n ≤ 7 * 0.01716 * p ^ 2 := by
  obtain ⟨hl, hu⟩ := self_radial_reference_bounds
  have h := pow_le_pow_left₀ (by linarith only [hl]) hu.le 2
  rw [hn, mul_div_cancel₀ _ hs.ne', hV]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg p), sq_nonneg p]

/-- (FI3) and the estimates of (RE14) on the same six strong axes. -/
theorem self_fi_three {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u)
    (hα : ∀ i, 0 ≤ α i) (hα₂ : ∀ i, α i ^ 2 = firstHarmonicMass u * x i)
    (h₆ : 0.563 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (hw : (sixHarmonics u x).w + 0.29 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
      + 0.060 * x (Fin.last 6) ≤ 0.044)
    (r p : ℝ) (hp : p = 52 * r / 6.85) (hp₀ : 0 ≤ p) (hp' : p ≤ 1)
    (hr : let m := (∑ j : Fin 6, α j.castSucc) / 6
          r ^ 2 = 6 / (7 * (75 * Real.pi / 256) ^ 2) *
            ((∑ j : Fin 6, (α j.castSucc - m) ^ 2) / 7)) :
    let s := firstHarmonicMass u
    let ℓ := x (Fin.last 6)
    let v := spread x - (1 - ℓ) ^ 2 / 6
    let a := fun i : Fin 6 => Real.sqrt (x i.castSucc)
    let δ := fun i : Fin 6 => x i.castSucc - (7 - ℓ) / 6
    let S := ∑ i, a i
    let T := ∑ i, a i * δ i
    let b := fun i => (11.5 + 4.5 * δ i) * a i + 2 * (S * δ i - T)
    let Di := fun i => 15.36 - 12.9 * v + 38 / 13 * δ i - 3.44 * δ i ^ 2
    let C := fun i => 2 * Real.sqrt (16 * s / 6237) * (99 / 128 * Di i * a i - b i)
    let η := (∑ i, δ i ^ 3) / (7 * v)
    let c' := 6 / (7 * (75 * Real.pi / 256) * Real.sqrt 6)
    let S₀ := fun i => c' * Real.sqrt s * (a i - S / 6)
    let R := ∑ i, ∑ j ∈ Ioi i, a i * a j * (δ i - δ j) ^ 2
    let ρ := R / (42 * v)
    let ε := (7 - ℓ) / 6 + η / 2 - ρ
    let Λ := 36 * ((7 - ℓ) / 6) - S ^ 2 - 6 * T ^ 2 / (7 * v)
    (0.2827 - 0.0339 * p - 0.0026 * p ^ 2 - 0.0206 * ℓ) * p ≤ Real.sqrt v ∧
      Real.sqrt v ≤ (0.290 + 0.0344 * p) * p ∧
      2 / 693 * (s * v) * (245 - 35 * ℓ - 966 * η + 30240 * ε + 224 * Λ) ≤
        s * v * (0.708 - 1932 / 693 * η + 6.72 * p ^ 2) ∧
      |η| ≤ 0.48 ∧
      (Real.sqrt s * (0.100 - 2.56 * v) ≤ (∑ i, C i) / Real.sqrt 6 ∧
        (∑ i, C i) / Real.sqrt 6 ≤ Real.sqrt s * (0.102 - 1.67 * v)) ∧
      (∑ i, (C i - (∑ j, C j) / 6) ^ 2) ≤ s * v * (18.8 + 8.4 * η) ∧
      ∃ k : ℝ, 8.4 < k ∧ k < 9 ∧
        ∑ i, (C i - (∑ j, C j) / 6 + k * S₀ i) ^ 2 ≤ (0.44 * p ^ 2) ^ 2 := by
  intro s ℓ v a δ S T b Di C η c' S₀ R ρ ε Λ
  obtain ⟨hx, h7, -⟩ := frame_facts hF hs
  have hℓ := hx (Fin.last 6)
  have hw₀ : (1 - s) / s ≤ 0.044 := by
    change (sixHarmonics u x).w ≤ _
    linarith only [hw, hv, hℓ]
  obtain ⟨hs', -, ha', ha₀, hn⟩ := self_re_frame hs hw₀ hα hα₂ hF.antitone h₆
  obtain ⟨hfull, -, -, h₁, hNN⟩ := degreeMass_sums hu
  have hs₁ : s ≤ 1 := h₁.ge.trans (le_hasSum hfull 1 fun j _ => hNN j)
  obtain ⟨hd, hd2, -, hd', -⟩ := self_re_spread h7 hl hv'
  have ha (i) : a i ^ 2 = (7 - ℓ) / 6 + δ i := by
    unfold a δ
    rw [Real.sq_sqrt (hx _)]
    ring
  have hV := self_re_scale_p hp hr
  obtain ⟨hm, hm', he⟩ := self_re_bounds a δ hd hd2 ha ha₀ hℓ hl hs' hs₁ hp₀ hp' hV hn
  have hS := (self_re_spread_center a δ hd ha).2.1
  have hn' := (self_re_n_bounds hs' hs₁ hp₀ hp' hl hV hn hS).2.1
  have hp₂ := pow_le_pow_left₀ hp₀ hp' 2
  have hn₀ := hn'.trans (show 0.1255 * p ^ 2 ≤ 0.1255 by linarith only [hp₂])
  have hA (i) := (ha' i).le
  refine ⟨hm, hm', he, (self_re_eta hd hd2 hv').2.2.2.le,
    self_fi_trace a δ hd hd2 ha hA hd' hℓ hl hv'.le hs.le hn₀,
    self_fi_norm a δ hd hd2 ha hA hd' hℓ hl hv' hs.le hn₀, ?_⟩
  exact self_fi_alignment a δ hd hd2 ha hA hd' hℓ hl hv' hs.le hp₀ hp' hn'
    (self_fi_three_variance hs hn hV) (hm'.trans
      (mul_le_mul_of_nonneg_right (by linarith only [hp']) hp₀))

end HarmonicMap
