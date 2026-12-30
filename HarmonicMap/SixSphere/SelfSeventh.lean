module

public import HarmonicMap.SixSphere.SelfSixth
public import HarmonicMap.SixSphere.SelfSeventhEven
public import HarmonicMap.SixSphere.SelfSeventhVariance
public import HarmonicMap.SixSphere.SelfSeventhReserve
public import HarmonicMap.SixSphere.SelfSeventhTangent

/-!
# The fourth exclusion for smooth self-links

III.1.9, `main.tex` lines 6835–6908. The stronger contraction bound
(CT) enters through (QC). The projection term is the only loss after
absorbing the variance payment into the even-degree coefficients.
-/

open Metric Matrix

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem seventh_radius {s μ d aStar : ℝ} (hs : 0 < s) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hd : d ≤ 0.36) (hlo : √s / μ ≤ aStar) (hhi : aStar ≤ √(s * (1 + 2 * d / 9))) :
    let a : ℝ := 0.56
    let c : ℝ := 1.6
    let T₀ := 2.5 * (2.25 * (1 - a) ^ 2) - a * (4.5 - 7.1 * a)
    let G := fun β γ : ℝ => (0.36 + 3 * γ / 11) + β * T₀
    let W := fun β γ : ℝ =>
      52.5 * (β * a ^ 2) + 16 * G β γ + 135 / 11 * (0.44 + 2 * γ)
    let Lc := fun β : ℝ => 62.5 * β * a * c
    let r := fun β γ : ℝ => (28 * G β γ * μ + Lc β * aStar / √s) / (2 * W β γ)
    0.90 < r 0.48 0.045 ∧ r 0.48 0.045 < 1 := by
  have hs' := Real.sqrt_pos.mpr hs
  have hα0 : 1 / μ ≤ aStar / √s := by
    rw [le_div_iff₀ hs']
    exact (le_of_eq (by ring)).trans hlo
  have hα1 : aStar / √s ≤ 1.04 := by
    rw [div_le_iff₀ hs']
    refine hhi.trans ?_
    rw [Real.sqrt_mul hs.le, mul_comm]
    apply mul_le_mul_of_nonneg_right _ hs'.le
    rw [Real.sqrt_le_left (by norm_num)]
    linarith only [hd]
  have hα : 2 - μ ≤ aStar / √s := by
    refine le_trans ?_ hα0
    rw [le_div_iff₀ hμ0]
    linarith only [sq_nonneg (μ - 1)]
  dsimp only
  simp only [mul_div_assoc _ aStar]
  rw [lt_div_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]
  constructor <;> linarith only [hμ1, hα, hα1]

private theorem seventh_height {z x d t X : ℝ} (hd : 0 ≤ d) (hX : X ≤ 2.19) :
    let β : ℝ := 0.48
    let γ : ℝ := 0.045
    let a : ℝ := 0.56
    let h₀ := a * (4.5 - 7.1 * a)
    let T₀ := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
    let Q := 0.44 + 2 * γ
    let A₀ := 0.36 + 3 * γ / 11
    let G := A₀ + β * T₀
    let g := t / (1 - 8 * t / 27)
    let L := 13.5 + 30 * a ^ 2
    let B := (L + 0.8 * a ^ 2 * z + 4.8 * a ^ 2 * z * (x + 1 / 18) + T₀ * d
      + 4 * g / (1 - 13 * z / 54)) / 18
    let H := β * B + A₀ * d / 18
    let w := z * x
    let A := 0.3818 + 0.3136 / 60 * (16 / 15) * z + 0.025088 * w +
      g / (15 * (1 - 13 * z / 54))
    let O := H - 0.10 + γ - 13 / 44 * Q * (X - 1)
    H = 1.6 * A + G * d / 18 ∧
      (0.3818 ≤ A → 0.61088 ≤ H ∧ 0 < O) ∧
      ∀ y : ℝ, A ≤ y → H ≤ 1.6 * y + 0.04190 * d := by
  intro β γ a h₀ T₀ Q A₀ G g L B H w A O
  have he : H = 1.6 * A + G * d / 18 := by
    dsimp only [H, A, G, B, L, w, a, β]
    rw [div_mul_eq_div_div g 15]
    ring
  refine ⟨he, ?_, ?_⟩
  · intro hA
    have hG : 0 ≤ G := by norm_num [G, A₀, β, γ, T₀, h₀, a]
    have hH : 0.61088 ≤ H := by
      rw [he]
      refine le_trans ?_ (le_add_of_nonneg_right (div_nonneg (mul_nonneg hG hd) (by norm_num)))
      exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left hA (by norm_num))
    refine ⟨hH, ?_⟩
    dsimp only [O, Q, γ]
    linarith only [hH, hX]
  · intro y hy
    have hG : G ≤ 18 * 0.04190 := by norm_num [G, A₀, β, γ, T₀, h₀, a]
    linarith only [hy, he, mul_le_mul_of_nonneg_right hG hd]

private theorem seventh_leading {z d J : ℝ} (hz : 0 < z) (hz' : z ≤ 0.94)
    (hd : 0 ≤ d) (hJ : J ≤ 1.005) :
    let β : ℝ := 0.48
    let γ : ℝ := 0.045
    let a : ℝ := 0.56
    let h₀ := a * (4.5 - 7.1 * a)
    let b₂ := 2.25 * (1 - a) ^ 2
    let T := 2.5 * b₂ - h₀
    let L := 13.5 + 30 * a ^ 2
    let F₀ := 4 / (1 - 13 * z / 54) - L / 18 - 3.5 * b₂ - 0.8 * a ^ 2 * (1 + 2 * z / 27)
    let F₁ := 4.2 * a ^ 2 + T * (1 + z / 18)
    let A := 21 * d / (9 + 23 * d)
    let F := β * F₀ + (0.852 + 0.308 * A - 0.02 * z - β * F₁
        + γ * (23 / 11 - J - z / 66)) * (d / z) - (0.66 + 14 / 11 * γ)
    1.92 / (1 - 0.2407 * z) - 2.1804 - 0.00894 * z +
      ((-0.1134 + 0.308 * A) / z - 0.04190) * d ≤ F := by
  intro β γ a h₀ b₂ T L F₀ F₁ A F
  have hc : 4 / (1 - 0.2407 * z) ≤ 4 / (1 - 13 * z / 54) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith only [hz']) (by linarith only [hz])
  have hβ : 1.92 / (1 - 0.2407 * z) ≤ 0.48 * (4 / (1 - 13 * z / 54)) := by
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hc (by norm_num))
  have hm := div_nonneg hd hz.le
  have he : z * (d / z) = d := mul_div_cancel₀ _ hz.ne'
  have hx (v c : ℝ) : (v / z - c) * d = v * (d / z) - c * d := by ring
  dsimp only [F, F₀, F₁, L, T, h₀, b₂, a, β, γ]
  rw [hx]
  linarith only [hβ, hz, hd, hm, he, mul_le_mul_of_nonneg_right hJ hm]

private theorem seventh_mean {z w e d : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 0.94)
    (he : 0 ≤ e) (hw : 0 ≤ w) (hw' : w ≤ z * (1 / 8 + 1.75 * e)) (hd : 0 ≤ d) :
    let β : ℝ := 0.48
    let γ : ℝ := 0.045
    let a : ℝ := 0.56
    let c : ℝ := 1.6
    let h₀ := a * (4.5 - 7.1 * a)
    let T := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
    let G := 0.36 + 3 * γ / 11 + β * T
    let L := β * a ^ 2
    let t := z / (1 + w)
    let g := t / (1 - 8 * t / 27)
    let A := 0.3818 + 0.3136 / 60 * (16 / 15) * z + 0.025088 * w +
      g / (15 * (1 - 13 * z / 54))
    let mc := fun H : ℝ => -24 * H - 6 * (0.3 + γ) + 61.25 * L - 6 * G
      + 6.25 * β * (2 * c * (6 - 5 * a) - c ^ 2 + 32 * c / 9 * g
        - 6 * c ^ 2 * w + 50 / 3 * c ^ 2 * z * e * (1 + 8 * g / 27))
    0.3818 ≤ A ∧
      10.99 - 1.29 * d + 1.184 * z + 2.48 * z ^ 2 - 3.3 * (t * (1 + 6 * e)) ≤
        mc (1.6 * A + G * d / 18) - 10.5 * (t * (1 + 6 * e)) := by
  have hm := self_short_mean_rows 0.30 0.02 hz hz' he hw hw' hd
  refine ⟨hm.1, ?_⟩
  dsimp only
  linarith only [hm.2.1 rfl rfl, hd]

private theorem seventh_collect
    {F A o r m k e V q U RC Q G d T N R L z t : ℝ}
    (hz : 0 ≤ z) (hd : d ≤ 0.36) (he : 0 ≤ e) (hr : 0 ≤ r) (ho : 0 < o)
    (hR : R = 1 + 6 * e) (hR' : R ≤ 1.39) (ht : t ≤ z)
    (hq : 0 ≤ q) (hU : 0 ≤ U) (hV : V ≤ 0.32 * d)
    (hl : L ≤ F - A)
    (hm : 10.99 - 1.29 * d + 1.184 * z + 2.48 * z ^ 2 - 3.3 * (t * R) ≤ m - k)
    (hb : 0 ≤ Q * q + (-G * 0.40 * d * U + T) + N - 0.32 * d * (q + U))
    (hp : RC ≤ R * 0.0135)
    (hg : F + o * r + ((m - k - 7.5) * e - V * (q + U) - RC + Q * q
      - G * 0.40 * d * U + T + N) ≤ A) : L ≤ 0.0135 := by
  have hR0 : 0 ≤ R := by linarith only [hR, he]
  have htr := mul_le_mul ht hR' hR0 hz
  have hm' : 6 * 0.0135 ≤ m - k - 7.5 := by
    linarith only [hd, htr, hm, sq_nonneg (z - 0.69), hz]
  linarith only [hl, hg, hp, hb, mul_le_mul_of_nonneg_right hm' he,
    mul_nonneg ho.le hr, mul_le_mul_of_nonneg_right hV (add_nonneg hq hU), hR]

/-- The energy bound of (G4), after the reduction to d < .36. -/
theorem self_energy_lt_056 {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0.704 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 2.323)
    (hd : spread x ≤ 0.36) (hz' : (sixHarmonics u x).z < 0.665)
    (he' : (sixHarmonics u x).eStar < 0.065)
    (he23 : 0.58 ≤ (sixHarmonics u x).z → (sixHarmonics u x).eStar < 0.023) :
    (sixHarmonics u x).z < 0.56 := by
  by_contra! h56
  have hz94 := hz'.trans (by norm_num : (0.665 : ℝ) < 0.94)
  let D := sixHarmonics u x
  let d := spread x
  let β : ℝ := 0.48
  let γ : ℝ := 0.045
  let a : ℝ := 0.56
  let h₀ := a * (4.5 - 7.1 * a)
  let T := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
  let G := 0.36 + 3 * γ / 11 + β * T
  let L₀ := β * a ^ 2
  let JStar := 18 * β * h₀
  let Dm := (110 * L₀ + 5 * JStar) / 7
  let W := 52.5 * L₀ + 16 * G + 135 / 11 * (0.44 + 2 * γ)
  obtain ⟨hs0, hz, hzmax, hZ0, he, hR, -, hw, hzw, hzt⟩ :=
    self_row_data (x := x) hu.toIsSmoothLink hs ht hZ
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hz0 : 0 < D.z := div_pos ht0 hs0
  obtain ⟨hw0, hs', hX, hZ', hE⟩ := self_sixth_range hu hF hs0 ht hz' he' he23
  obtain ⟨hR', -, -, -, hJ⟩ := self_short_range hu hF hs0 ht hz94 he'
  have hX' : x 0 ≤ 2.963 := hX.le.trans (by norm_num)
  have hx := (frame_facts hF hs0).1
  have hc := coupled_sixHarmonics hu.toIsSmoothLink hF hs0 ht (hx 0)
  have hw' : D.w ≤ D.z * (1 / 8 + 1.75 * D.eStar) := hc.w_le.trans_eq (by ring)
  have hd0 : 0 ≤ d := spread_nonneg x
  have hts : D.t ≤ D.z := hzt.symm.le.trans (div_le_self hz (le_add_of_nonneg_right hw))
  have hm := seventh_mean hz hz94.le he hw hw' hd0
  rw [hzt] at hm
  have ho := seventh_height (z := D.z) (x := (1 - D.s) / D.t) (t := D.t) hd0 hX.le
  rw [hzw] at ho
  have hM := hm.2
  rw [← ho.1] at hM
  have hupp := (self_upper_h 0.30 0.02 hz hzmax.le hw (hw0.le.trans (by norm_num))
    (hzt.trans_lt ht') (le_refl 0)).1 rfl rfl
  simp only [hzt, mul_zero, zero_div, add_zero] at hupp
  obtain ⟨hH, hO⟩ := ho.2.1 hm.1
  have hupp' := ho.2.2 _ (hupp.trans (self_sixth_height hz'.le))
  have hH' := hupp'.trans (show 1.6 * 0.45175 + 0.04190 * d ≤ 0.738 by
    linarith only [hd])
  have hb := self_seventh_even hu.toIsSmoothLink hu.harmonic hF hs0 ht hX.le hd hH hH'
  have hl := seventh_leading hz0 hz94.le hd0 hJ.le
  obtain ⟨hAf, hDF, hD₀, hRC⟩ := self_seventh_reserve (s := D.s)
    hZ0 hZ'.le hR hc.v_nonneg hc.v_le
  have hx' : ∀ i, x i ≤ 2.19 := fun i => (hF.antitone (Fin.zero_le i)).trans hX.le
  have hsum := (frame_facts hF hs0).2.1
  have hC := (self_sixth_inverse hx hsum hx' hs'.le (hd.trans (by norm_num))).2 hd
  have hd' : spread x ≤ 1.51 := hd.trans (by norm_num)
  obtain ⟨hlo, hhi⟩ := (angular_inverse_estimates_wide hu.toIsSmoothLink hu.harmonic hF
    hs0 ht hd').1
  obtain ⟨hr, hr'⟩ := seventh_radius hs0 (lengthMean_pos hF hs0) (lengthMean_mem hF hs0).2.2
    hd hlo hhi
  have hv := self_seventh_variance hx hsum hx' hd _ hr.le hr'.le
  have hem := self_even_mean_le hu.toIsSmoothLink hu.harmonic hF hs0 ht hX' hd'
  have hV : W ^ 2 * (0.0136 * d) / (4 * 7.5) ≤ 0.32 * d := by
    rw [div_le_iff₀ (by norm_num)]
    dsimp only [W, G, L₀, T, h₀, β, γ, a]
    linarith only [hd0]
  have hJJ : 2.5 * L₀ ≤ JStar := by norm_num [JStar, h₀, L₀, a, β]
  have hG : 0 ≤ G := by norm_num [G, β, γ, T, h₀, a]
  have hW : 0 < W := by norm_num [W, L₀, G, β, γ, T, h₀, a]
  have hD : 0.60 * Dm ≤ Dm := by norm_num [Dm, JStar, h₀, L₀, a, β]
  have hgc := self_scalar_comparison hu hF hs0 ht ht' hzmax (by norm_num : (0 : ℝ) < 68)
    (isLinearBound_self_68 hu (lt_trans (by norm_num) hs') ht hE)
    (by norm_num : 0 < β) (by norm_num : 0 ≤ γ)
    hem hd' hC (by norm_num : (0 : ℝ) < 10.5) (by norm_num : (0 : ℝ) < 7.5)
    a 1.6 (0.60 * Dm) (0.0136 * d) hG hJJ hD hAf hDF hD₀ hW hv
  have hro := (even_degree_identity (x := x) hu.toIsSmoothLink hs0 ht).2.2.2.2
  obtain ⟨hU, -⟩ := self_even_mass_cost hc
  have h := seventh_collect hz hd he hro hO rfl hR'.le hts (hc.q_nonneg 2) hU
    hV hl hM hb hRC hgc
  exact (not_lt_of_ge h) (self_seventh_tangent h56 hz'.le hd0 hd)

/-- Through (G4), either the link is an isometry or it admits a matched frame
with normalized excess below .56 and spread below .36. -/
theorem isometry_or_fourth_bounds_self
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin 7)}
    (hu : IsStableLink 6 6 u)
    (hnc : ∃ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
      ∃ η ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1, u ξ ≠ u η) :
    (∃ A : Matrix (Fin 7) (Fin 7) ℝ, Aᵀ * A = 1 ∧
      ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1,
        u ξ = toEuclideanLin A ξ) ∨
    ∃ (e f : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7)))
      (α x : Fin 7 → ℝ), IsSingularFrame u e x ∧ Antitone α ∧ (∀ i, 0 ≤ α i) ∧
      (∀ i, firstHarmonic u (e i) = α i • f i) ∧
      (∀ i, (firstHarmonic u).adjoint (f i) = α i • e i) ∧
      let D := sixScalars u x
      (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 7 ∧
      linkEnergy u / (1 - D.B) - 6 < 1.8 ∧
      0 < D.t ∧ D.t < 1.8 ∧ 0 ≤ D.eStar ∧ D.eStar < 0.065 ∧ D.z < 0.56 ∧
      D.Z₀ < 0.807 ∧ 0.877 < D.s ∧
      D.w ≤ D.z * (1 / 8 + 1.75 * D.eStar) ∧
      x 0 < 2.19 ∧ spread x < 0.36 := by
  rcases isometry_or_sixth_bounds_self hu hnc with h |
    ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hb, hz, hZ, hs,
      hw, hX, hd, hm⟩
  · exact Or.inl h
  have hz' := self_energy_lt_056 hu hF (lt_trans (by norm_num) hs) (sub_pos.mp ht) ht'
    (hZ.trans (by norm_num)) hd.le hz hb hm
  exact Or.inr ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hb, hz',
    hZ, hs, hw, hX, hd⟩

end HarmonicMap
