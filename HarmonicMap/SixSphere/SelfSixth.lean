module

public import HarmonicMap.SixSphere.SelfFifth
public import HarmonicMap.SixSphere.SelfSixthBudget
public import HarmonicMap.SixSphere.SelfSixthEven
public import HarmonicMap.SixSphere.SelfSixthHeight
public import HarmonicMap.SixSphere.SelfSixthInverse
public import HarmonicMap.SixSphere.SelfSixthRange
public import HarmonicMap.SixSphere.SelfSixthReserve

/-!
# Reduction to spread below .36

III.1.9, `main.tex` lines 6760–6813. The gain on the higher-degree
tail pays the variance contribution before taking the positive part.
-/

open Metric Matrix

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem sixth_collect
    {F A o r m k e V q U RC Q G d T N R v B L z : ℝ}
    (hz : 0 ≤ z) (hd : d ≤ 0.47) (he : 0 ≤ e) (hr : 0 ≤ r) (ho : 0 < o)
    (hR : R = 1 + 6 * e) (hv : v ≤ 1)
    (hq : 0 ≤ q) (hU : 0 ≤ U) (h8 : 8 * (q + U) ≤ R * v)
    (hB : 0 ≤ B) (hb' : 0.0075 + B / 8 ≤ 0.0375) (hV : V ≤ 0.471 * d)
    (hl : L ≤ F - A) (hm : 5.45 - 0.806 * d + 0.74 * z + 1.55 * z ^ 2 ≤ m - k)
    (hb : -(B * q) ≤ Q * q + (-G * 0.40 * d * U + T) + N - 0.471 * d * (q + U))
    (hp : RC ≤ R * 0.0075)
    (hg : F + o * r + ((m - k - 4.65) * e - V * (q + U) - RC + Q * q
      - G * 0.40 * d * U + T + N) ≤ A) : L ≤ 0.0075 + B / 8 := by
  have hR0 : 0 ≤ R := by linarith only [hR, he]
  have h8' := h8.trans (mul_le_of_le_one_right hR0 hv)
  have hc : B * q ≤ R * (B / 8) := by
    linarith only [mul_le_mul_of_nonneg_left h8' hB, mul_nonneg hB hU]
  have hm' : 6 * (0.0075 + B / 8) ≤ m - k - 4.65 := by
    linarith only [hb', hd, hz, hm, sq_nonneg z]
  linarith only [hl, hg, hp, hb, hc, mul_le_mul_of_nonneg_right hm' he,
    mul_nonneg ho.le hr, mul_le_mul_of_nonneg_right hV (add_nonneg hq hU),
    congrArg (· * (0.0075 + B / 8)) hR]

/-- The spread bound after (G3), using the conditional improvement in the mean. -/
theorem self_spread_lt_036 {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0.704 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 2.323)
    (hd : spread x ≤ 0.47) (hz' : (sixHarmonics u x).z < 0.665)
    (he' : (sixHarmonics u x).eStar < 0.065)
    (he23 : 0.58 ≤ (sixHarmonics u x).z → (sixHarmonics u x).eStar < 0.023) :
    spread x < 0.36 := by
  by_contra! h36
  have hd75 : spread x ≤ 0.75 := hd.trans (by norm_num)
  have hz94 := hz'.trans (by norm_num : (0.665 : ℝ) < 0.94)
  let D := sixHarmonics u x
  let d := spread x
  let β : ℝ := 0.30
  let γ : ℝ := 0.02
  let a : ℝ := 0.56
  let h₀ := a * (4.5 - 7.1 * a)
  let T := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
  let G := 0.36 + 3 * γ / 11 + β * T
  let L₀ := β * a ^ 2
  let JStar := 18 * β * h₀
  let Dm := (110 * L₀ + 5 * JStar) / 7
  let W := 52.5 * L₀ + 16 * G + 135 / 11 * (0.44 + 2 * γ)
  obtain ⟨hs0, hz, hzmax, hZ0, he, hR, hr, hw, hzw, hzt⟩ :=
    self_row_data (x := x) hu.toIsSmoothLink hs ht hZ
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hz0 : 0 < D.z := div_pos ht0 hs0
  obtain ⟨hw0, hs', hX, hZ', hE⟩ := self_sixth_range hu hF hs0 ht hz' he' he23
  have hJ := (self_short_range hu hF hs0 ht hz94 he').2.2.2.2
  have hX' : x 0 ≤ 2.963 := hX.le.trans (by norm_num)
  have hx := (frame_facts hF hs0).1
  have hc := coupled_sixHarmonics hu.toIsSmoothLink hF hs0 ht (hx 0)
  have hw' : D.w ≤ D.z * (1 / 8 + 1.75 * D.eStar) := hc.w_le.trans_eq (by ring)
  have hd0 : 0 ≤ d := spread_nonneg x
  have hm := self_short_mean_rows β γ hz hz94.le he hw hw' hd0
  rw [hzt] at hm
  have ho := (self_row_odd_coefficient β γ (t := (sixHarmonics u x).t)
    hz hzmax hr hd0 (sub_pos.mpr ht).le ht' hX').1 rfl rfl
  rw [hzw] at ho
  have hM := hm.2.1 rfl rfl
  rw [← ho.1] at hM
  have hupp := (self_upper_h β γ hz hzmax.le hw (hw0.le.trans (by norm_num))
    (hzt.trans_lt ht') hd0).1 rfl rfl
  rw [hzt, ← ho.1] at hupp
  have hUpp := (self_sixth_height hz'.le).trans (by norm_num : (0.45175 : ℝ) ≤ 0.452)
  have hheight := hupp.trans (add_le_add_left hUpp _)
  obtain ⟨-, -, hG, -, hW, -, -, -, -, -, -, -, -, -⟩ :=
    (self_row_constants β γ).2.1 rfl rfl
  have hG0 : 0.60412 < G := hG
  have hH := (add_le_add hm.1
    (show 0.03356 * d ≤ G * d / 18 by
      linarith only [hd0, mul_le_mul_of_nonneg_right hG0.le hd0])).trans_eq ho.1.symm
  have henv := self_sixth_budget hz0 hz'.le h36 hd hH hheight
  have hb := self_sixth_even hu.toIsSmoothLink hu.harmonic hF hs0 ht hX.le hd hH
  have hl := (self_short_leading β γ hz0 hz94.le hd0 hJ.le).1 rfl rfl
  obtain ⟨hAf, hDF, hD₀, hRC⟩ := self_sixth_reserve (s := D.s)
    hZ0 hZ'.le hR hc.v_nonneg hc.v_le
  have hx' : ∀ i, x i ≤ 2.19 := fun i => (hF.antitone (Fin.zero_le i)).trans hX.le
  have hC := (self_sixth_inverse hx (frame_facts hF hs0).2.1 hx' hs'.le hd).1
  have hv := (self_short_inputs hu hF hs0 ht hz94 he' hd75).2.2.2.1
  have hd' : spread x ≤ 1.51 := hd.trans (by norm_num)
  have hem := self_even_mean_le hu.toIsSmoothLink hu.harmonic hF hs0 ht hX' hd'
  have hV : W ^ 2 * (0.0207 * d) / (4 * 4.65) ≤ 0.471 * d := by
    rw [div_le_iff₀ (by norm_num)]
    dsimp only [W, G, L₀, T, h₀, β, γ, a]
    linarith only [hd0]
  have hJJ : 2.5 * L₀ ≤ JStar := by norm_num [JStar, h₀, L₀, a, β]
  have hD : 0.55 * Dm ≤ Dm := by norm_num [Dm, JStar, h₀, L₀, a, β]
  have hgc := self_scalar_comparison hu hF hs0 ht ht' hzmax (by norm_num : (0 : ℝ) < 68)
    (isLinearBound_self_68 hu (lt_trans (by norm_num) hs') ht hE)
    (by norm_num : 0 < β) (by norm_num : 0 ≤ γ) hem hd' hC
    (by norm_num : (0 : ℝ) < 4.5) (by norm_num : (0 : ℝ) < 4.65)
    a 1.6 (0.55 * Dm) (0.0207 * d) (le_trans (by norm_num) hG0.le) hJJ hD
    hAf hDF hD₀ (lt_trans (by norm_num) hW) hv
  have hro := (even_degree_identity (x := x) hu.toIsSmoothLink hs0 ht).2.2.2.2
  obtain ⟨hU, h8⟩ := self_even_mass_cost hc
  have h := sixth_collect hz hd he hro ho.2 rfl hc.v_le (hc.q_nonneg 2) hU h8
    (le_max_right _ _) henv.1 hV hl hM hb hRC hgc
  exact (not_lt_of_ge h) henv.2

/-- Consequences of (G3) and the sharper spread estimate, in the same frame. -/
theorem isometry_or_sixth_bounds_self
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
      0 < D.t ∧ D.t < 1.8 ∧ 0 ≤ D.eStar ∧ D.eStar < 0.065 ∧ D.z < 0.665 ∧
      D.Z₀ < 0.807 ∧ 0.877 < D.s ∧
      D.w ≤ D.z * (1 / 8 + 1.75 * D.eStar) ∧
      x 0 < 2.19 ∧ spread x < 0.36 ∧ (0.58 ≤ D.z → D.eStar < 0.023) := by
  rcases isometry_or_third_bounds_self hu hnc with h |
    ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hb, hz, hZ, hs,
      hw, -, hd, hm⟩
  · exact Or.inl h
  have hd' := self_spread_lt_036 hu hF hs (sub_pos.mp ht) ht' hZ hd.le hz hb hm
  obtain ⟨-, hs', hX, hZ', -⟩ := self_sixth_range hu hF (lt_trans (by norm_num) hs)
    (sub_pos.mp ht) hz hb hm
  exact Or.inr ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hb, hz,
    hZ', hs', hw, hX, hd', hm⟩

end HarmonicMap
