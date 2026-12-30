module

public import HarmonicMap.SixSphere.SelfMomentSixAxis
public import HarmonicMap.SixSphere.SelfMomentSixDiagonal
public import HarmonicMap.SixSphere.SelfMomentSixNorm
public import HarmonicMap.SixSphere.SelfMomentSixError
public import HarmonicMap.SixSphere.SelfMomentSixSource
public import HarmonicMap.SixSphere.SelfMomentFourAxis
public import HarmonicMap.SixSphere.SelfFIThree
import HarmonicMap.SixSphere.SelfG16Variance
import HarmonicMap.SixSphere.SelfRadialReference
import HarmonicMap.SixSphere.AngularFrame
import HarmonicMap.SixSphere.DegreeSums

/-!
# The coefficients of the strong centers

III.3E.3, `main.tex` lines 13223–13307. Evaluate (M.6) in the
same frame as (FI3) and (M.4), including the scalar translation
and the direction of the trace-free part.
-/

open Finset

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- The centers in (M.4) and their bounds (M.6) for the link. -/
theorem self_moment_six {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (hs' : 0.938 < firstHarmonicMass u)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hα : ∀ i, 0 ≤ α i) (hα₂ : ∀ i, α i ^ 2 = firstHarmonicMass u * x i)
    (h₆ : 0.563 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : 0 ≤ spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
    (hv' : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 < 0.059)
    (hw : (sixHarmonics u x).w + 0.29 * (spread x - (1 - x (Fin.last 6)) ^ 2 / 6)
      + 0.060 * x (Fin.last 6) < 0.044)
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
    let R := ∑ i, ∑ j ∈ Ioi i, a i * a j * (δ i - δ j) ^ 2
    let ρ := R / (42 * v)
    let ε := (7 - ℓ) / 6 + η / 2 - ρ
    let Λ := 36 * ((7 - ℓ) / 6) - S ^ 2 - 6 * T ^ 2 / (7 * v)
    let F := 2 / 693 * (s * v) * (245 - 35 * ℓ - 966 * η + 30240 * ε + 224 * Λ)
    let D := 16.70 - 20.1 * Real.sqrt v - 37.7 * v
    let σ := Real.sqrt (32 / 2079)
    let μ := (∑ i : Fin 6, α i.castSucc) / 6
    let M := fun i : Fin 6 => α i.castSucc - μ
    let N := ∑ i, M i ^ 2
    let H := (∑ i, C i) / Real.sqrt 6
    let o := μ / (84 * σ) - H / 23.36
    let B := fun i => M i / (84 * σ) - Real.sqrt 6 * (C i - (∑ j, C j) / 6) / 23.36
    p ^ 2 ≤ 17 * v → 10 < D →
    (∑ i, B i) = 0 ∧
    (∀ i, Real.sqrt (16 * s / 6237) * (99 / 128) * a i - C i / 23.36 =
      (o + B i) / Real.sqrt 6) ∧
    1.052 < μ ∧ μ < 1.074 ∧ 0.0965 < o ∧ o < 0.107 ∧
    (∑ i, M i) = 0 ∧ 1.86 ^ 2 * N ≤ 7 * v ∧ (∀ i, |M i| ≤ 1.30 * Real.sqrt v) ∧
    (∑ i, (M i ^ 2 - N / 6) ^ 2) ≤ (1.51 * v) ^ 2 ∧
    (∑ i, B i ^ 2) ≤ 6 * 0.264 ^ 2 * v ∧
    Real.sqrt F / D ≤ Real.sqrt v * (Real.sqrt (0.708 + 5.50 * Real.sqrt v + 114.24 * v) / D) ∧
    ∃ k' : ℝ, 0.430 < k' ∧ k' < 0.455 ∧
      (∑ i, (B i - k' * M i) ^ 2) ≤ (0.80 * v) ^ 2 := by
  intro s ℓ v a δ S T b Di C η R ρ ε Λ F D σ μ M N H o B hp₂ hD
  have hs : 0 < firstHarmonicMass u := lt_trans (by norm_num) hs'
  obtain ⟨hx, h7, -⟩ := frame_facts hF hs
  have hℓ := hx (Fin.last 6)
  have hw₀ : (1 - s) / s ≤ 0.044 := by
    change (sixHarmonics u x).w ≤ _
    linarith only [hw, hv, hℓ]
  obtain ⟨hs₀, ha', -, -, hn⟩ := self_re_frame hs hw₀ hα hα₂ hF.antitone h₆
  obtain ⟨hfull, -, -, h₁, hNN⟩ := degreeMass_sums hu
  have hs₁ : s ≤ 1 := h₁.ge.trans (le_hasSum hfull 1 fun j _ => hNN j)
  obtain ⟨hd, hd2, -⟩ := self_re_spread h7 hl hv'
  have ha (i) : a i ^ 2 = (7 - ℓ) / 6 + δ i := by
    unfold a δ
    rw [Real.sq_sqrt (hx _)]
    ring
  have hV := self_re_scale_p hp hr
  have hS := (self_re_spread_center a δ hd ha).2.1
  have hn' := (self_re_n_bounds hs₀ hs₁ hp₀ hp' hl hV hn hS).2.1
  have hp₃ := pow_le_pow_left₀ hp₀ hp' 2
  have hn₀ := hn'.trans (show 0.1255 * p ^ 2 ≤ 0.1255 by linarith only [hp₃])
  have hα' (i : Fin 6) : α i.castSucc = Real.sqrt s * a i := ha' _
  obtain ⟨hB, hC⟩ := self_moment_four_axis (fun i : Fin 6 => α i.castSucc) a C hs.le hα'
  obtain ⟨hM, hN, hM', hN'⟩ :=
    self_moment_six_diagonal _ a δ hs.le hs₁ hℓ hl hv hd hd2 ha hα' hn₀
  have hV' := self_g_sixteen_variance hs h7 hα hα₂ hℓ hl hv'.le
  have hε := self_g_sixteen_epsilon hs hℓ hl hv'.le hw hV'
    (div_nonneg (sum_nonneg (fun i _ => hα (Fin.castSucc (n := 6) i))) (by norm_num))
    (self_g_sixteen_moment_sq h7 hα₂)
  have hε₀ := (self_radial_displacement hu hA).2
  rw [show (∑ i : Fin 6, α i.castSucc) / 7 = 6 * μ / 7 by unfold μ; ring] at hε hε₀
  obtain ⟨-, -, hF', hη, ht, hC', k, hk, hk', he⟩ :=
    self_fi_three hu hF hs hα hα₂ h₆ hl hv hv' hw.le r p hp hp₀ hp' hr
  obtain ⟨hμ, hμ', ho, ho'⟩ :=
    self_moment_six_axis hs'.le hs₁ hl hv hv'.le hε₀ hε ht
  refine ⟨hB, hC, hμ, hμ', ho, ho', hM, hN, hM', hN',
    self_moment_six_norm M C hv hs.le hs₁ hη hN hC', ?_, ?_⟩
  · have hD₀ : 0 < D := lt_trans (by norm_num) hD
    rcases le_total 0 F with h | h
    · exact self_moment_six_source hv hs.le hs₁ (self_re_eta hd hd2 hv').2.2.1
        hp₂ h hF' hD₀
    rw [Real.sqrt_eq_zero_of_nonpos h, zero_div]
    positivity
  · let t := 6 / (7 * (75 * Real.pi / 256) * Real.sqrt 6)
    have he' : (∑ i, (C i - (∑ j, C j) / 6 + k * (t * M i)) ^ 2) ≤
        (0.44 * p ^ 2) ^ 2 := by
      refine le_trans (le_of_eq ?_) he
      refine sum_congr rfl fun i _ => ?_
      change _ = (C i - (∑ j, C j) / 6 + k * (t * Real.sqrt s * (a i - S / 6))) ^ 2
      simp only [M, μ, hα', ← mul_sum, S]
      ring
    exact ⟨_, self_moment_six_error M C hv hp₂ hk hk' he'⟩

end HarmonicMap
