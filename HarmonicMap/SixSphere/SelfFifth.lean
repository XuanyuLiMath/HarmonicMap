module

public import HarmonicMap.SixSphere.SelfFourth
public import HarmonicMap.SixSphere.SelfFifthLinear
public import HarmonicMap.SixSphere.SelfFifthTangent

/-!
# The third energy bound in the matched frame

III.1.9, `main.tex` lines 6682–6758. In the range z ≥ .665, use the improved
mass estimate, the linear bound 68 and the shortened comparison with α = .70.
-/

open Metric Matrix

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem fifth_height {z x d t X : ℝ} (hd : 0 ≤ d) (hX : X ≤ 2.32) :
    let β : ℝ := 0.47
    let γ : ℝ := 0.08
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
    H = 47 / 30 * A + G * d / 18 ∧
      (0.3818 ≤ A → 0.5981 ≤ H ∧ 0 < O) ∧
      ∀ y : ℝ, A ≤ y → H ≤ 47 / 30 * y + 0.04199 * d := by
  intro β γ a h₀ T₀ Q A₀ G g L B H w A O
  have he : H = 47 / 30 * A + G * d / 18 := by
    dsimp only [H, A, G, B, L, w, a, β]
    rw [div_mul_eq_div_div g 15]
    ring
  refine ⟨he, ?_, ?_⟩
  · intro hA
    have hG : 0 ≤ G := by norm_num [G, A₀, β, γ, T₀, h₀, a]
    have hH : 0.5981 ≤ H := by
      rw [he]
      refine le_trans ?_ (le_add_of_nonneg_right (div_nonneg (mul_nonneg hG hd) (by norm_num)))
      exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left hA (by norm_num))
    refine ⟨hH, ?_⟩
    dsimp only [O, Q, γ]
    linarith only [hH, hX]
  · intro y hy
    have hG : G ≤ 18 * 0.04199 := by norm_num [G, A₀, β, γ, T₀, h₀, a]
    linarith only [hy, he, mul_le_mul_of_nonneg_right hG hd]

private theorem fifth_collect {L z d t e R v B p : ℝ} (hz : 0 ≤ z) (ht : t ≤ z)
    (hd : d ≤ 0.47) (he : 0 ≤ e) (hR : R = 1 + 6 * e) (hR' : R ≤ 1.138)
    (hT : p + v / 8 * (0.50 * d + B) ≤ 0.10)
    (h : L + ((10.40 - 1.264 * d + 1.159 * z + 2.428 * z ^ 2 - 4.95 * (t * R))
      - 6.25) * e ≤ R * (p + v * ((B + 0.50 * d) / 8))) :
    L ≤ p + v / 8 * (0.50 * d + B) := by
  have hr : 0 ≤ R := by linarith only [he, hR]
  have ht' : t * R ≤ z * 1.138 := mul_le_mul ht hR' hr hz
  let T := p + v / 8 * (0.50 * d + B)
  have hm : 6 * T ≤ 10.40 - 1.264 * d + 1.159 * z + 2.428 * z ^ 2
      - 4.95 * (t * R) - 6.25 := by
    change T ≤ 0.10 at hT
    linarith only [hd, ht', hT, sq_nonneg (z - 0.922), hz]
  rw [show v * ((B + 0.50 * d) / 8) = v / 8 * (0.50 * d + B) by ring] at h
  change _ ≤ R * T at h
  change L ≤ T
  linarith only [h, mul_le_mul_of_nonneg_right hm he, congrArg (· * T) hR]

/-- The remaining exclusion in (G3). -/
theorem self_energy_lt_0665 {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0.704 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 2.323)
    (hd : spread x ≤ 0.47) (hz' : (sixHarmonics u x).z < 0.94)
    (he' : (sixHarmonics u x).eStar < 0.065) :
    (sixHarmonics u x).z < 0.665 := by
  by_contra! h665
  have he23 := self_mean_lt_023 hu hF hs ht ht' hZ hd hz' he' (by linarith only [h665])
  have hd75 : spread x ≤ 0.75 := hd.trans (by norm_num)
  let D := sixHarmonics u x
  let d := spread x
  let β : ℝ := 0.47
  let γ : ℝ := 0.08
  let a : ℝ := 0.56
  let h₀ := a * (4.5 - 7.1 * a)
  let T := 2.5 * (2.25 * (1 - a) ^ 2) - h₀
  let G := 0.36 + 3 * γ / 11 + β * T
  let L₀ := β * a ^ 2
  let JStar := 18 * β * h₀
  let Dm := (110 * L₀ + 5 * JStar) / 7
  let W := 52.5 * L₀ + 16 * G + 135 / 11 * (0.44 + 2 * γ)
  obtain ⟨hs0, hz, hzmax, -, he, hR, -, hw, hzw, hzt⟩ :=
    self_row_data (x := x) hu.toIsSmoothLink hs ht hZ
  have ht0 : 0 < D.t := sub_pos.mpr ht
  have hz0 : 0 < D.z := div_pos ht0 hs0
  have hZr : D.Z₀ = D.z * D.R₀ := by
    change (D.t + 6 * D.B) / D.s = D.t / D.s * (1 + 6 * (D.B / D.t))
    have h : 0 < D.s := hs0
    field_simp
  obtain ⟨hR', hw0, hs', hX, hJ⟩ := self_short_range hu hF hs0 ht hz' he'
  have hX' : x 0 ≤ 2.963 := hX.le.trans (by norm_num)
  have hx := (frame_facts hF hs0).1
  have hc := coupled_sixHarmonics hu.toIsSmoothLink hF hs0 ht (hx 0)
  have hw' : D.w ≤ D.z * (1 / 8 + 1.75 * D.eStar) := hc.w_le.trans_eq (by ring)
  have hd0 : 0 ≤ d := spread_nonneg x
  have hts : D.t ≤ D.z := hzt.symm.le.trans (div_le_self hz (le_add_of_nonneg_right hw))
  have hR138 : D.R₀ < 1.138 := by
    change 1 + 6 * D.eStar < 1.138
    linarith only [he23]
  change 0 < firstHarmonicMass u at hs0
  have hs865 : 0.865 < firstHarmonicMass u := by
    have hw1 : D.w < 0.156 := by
      linarith only [hw', hz', mul_lt_mul_of_pos_left he23 hz0]
    change (1 - firstHarmonicMass u) / firstHarmonicMass u < 0.156 at hw1
    linarith only [(div_lt_iff₀ hs0).mp hw1]
  have hX32 : x 0 ≤ 2.32 := by
    have hte : linkEnergy u - 6 < 0.94 * firstHarmonicMass u := (div_lt_iff₀ hs0).mp hz'
    have hp := (projection_bounds le_rfl hu ht.le).2.1 (e 0) (e.norm_eq_one 0)
    rw [← real_inner_self_eq_norm_sq, hF.inner_firstHarmonic, ite_eq_left rfl] at hp
    apply le_of_mul_le_mul_left _ hs0
    linarith only [hp, hte, hs865]
  have hE : linkEnergy u < 6.94 := by
    have h : linkEnergy u - 6 < 0.94 := hts.trans_lt hz'
    linarith only [h]
  have hm := self_short_mean_rows β γ hz hz'.le he hw hw' hd0
  rw [hzt] at hm
  have ho := fifth_height (z := D.z) (x := (1 - D.s) / D.t) (t := D.t) hd0 hX32
  rw [hzw] at ho
  have hM := hm.2.2.2 rfl rfl
  rw [← ho.1] at hM
  have hupp := (self_upper_h 0.30 0.02 hz hzmax.le hw (hw0.le.trans (by norm_num))
    (hzt.trans_lt ht') (le_refl 0)).1 rfl rfl
  simp only [hzt, mul_zero, zero_div, add_zero] at hupp
  obtain ⟨hH, hO⟩ := ho.2.1 hm.1
  have henv := self_fifth_budget h665 hz'.le hd0 hd hc.v_nonneg hc.v_le hH (ho.2.2 _ hupp)
  have hb := (self_short_even hu.toIsSmoothLink hu.harmonic hF hs0 ht
    (hX.le.trans (by norm_num)) hd75 β γ _).2.2 rfl rfl hX32 hH
  have hl := (self_short_leading β γ hz0 hz'.le hd0 hJ.le).2.2 rfl rfl
  obtain ⟨hAf, hDF, hD₀, hRC⟩ :=
    (self_short_reserve β γ hs'.le hz hZr hR hR'.le hc.v_nonneg hc.v_le).2.2
      rfl rfl hs865.le hR138.le
  obtain ⟨-, -, hC, -, -, hv, -⟩ := self_short_inputs hu hF hs0 ht hz' he' hd75
  have hd' : spread x ≤ 1.51 := hd.trans (by norm_num)
  have hem := self_even_mean_le hu.toIsSmoothLink hu.harmonic hF hs0 ht hX' hd'
  have hV : W ^ 2 * (0.0165 * d) / (4 * 6.25) ≤ 0.50 * d := by
    rw [div_le_iff₀ (by norm_num)]
    dsimp only [W, G, L₀, T, h₀, β, γ, a]
    linarith only [hd0]
  have hJJ : 2.5 * L₀ ≤ JStar := by norm_num [JStar, h₀, L₀, a, β]
  have hG : 0 ≤ G := by norm_num [G, β, γ, T, h₀, a]
  have hW : 0 < W := by norm_num [W, L₀, G, β, γ, T, h₀, a]
  have hD : 0.70 * Dm ≤ Dm := by norm_num [Dm, JStar, h₀, L₀, a, β]
  have hgc := self_scalar_comparison hu hF hs0 ht ht' hzmax (by norm_num : (0 : ℝ) < 68)
    (isLinearBound_self_68 hu hs865 ht hE) (by norm_num : 0 < β) (by norm_num : 0 ≤ γ)
    hem hd' (hC hd hs865.le) (by norm_num : (0 : ℝ) < 12) (by norm_num : (0 : ℝ) < 6.25)
    a 1.6 (0.70 * Dm) (0.0165 * d) hG hJJ hD hAf hDF hD₀ hW hv
  have hro := (even_degree_identity (x := x) hu.toIsSmoothLink hs0 ht).2.2.2.2
  obtain ⟨hU, h8⟩ := self_even_mass_cost hc
  have h := self_short_collect he hro hO (hc.q_nonneg 2) hU h8 (le_max_right _ _)
    (by positivity) hV hl hM hb hRC hgc
  have hle := fifth_collect hz hts hd he rfl hR138.le henv.1 h
  exact (not_lt_of_ge (hle.trans henv.2)) (self_fifth_tangent h665 hz'.le hd0 hd)

/-- The alternative after (G3), retaining the full matched singular frame. -/
theorem isometry_or_third_bounds_self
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
      D.Z₀ < 2.323 ∧ 0.704 < D.s ∧
      D.w ≤ D.z * (1 / 8 + 1.75 * D.eStar) ∧
      x 0 < 2.45 ∧ spread x < 0.47 ∧ (0.58 ≤ D.z → D.eStar < 0.023) := by
  rcases isometry_or_second_bounds_self hu hnc with h |
    ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hb, hz, hZ, hs, hw, -, hd⟩
  · exact Or.inl h
  have hd' := self_spread_lt_047 hu hF hs (sub_pos.mp ht) ht' hZ hd.le hz hb
  have hz' := self_energy_lt_0665 hu hF hs (sub_pos.mp ht) ht' hZ hd'.le hz hb
  have hX := (self_short_range hu hF (lt_trans (by norm_num) hs)
    (sub_pos.mp ht) hz hb).2.2.2.1
  exact Or.inr ⟨e, f, α, x, hF, hα, hα₀, hA, hA', hx, h7, he, ht, ht', hB, hb, hz',
    hZ, hs, hw, hX, hd', self_mean_lt_023 hu hF hs (sub_pos.mp ht) ht' hZ hd'.le hz hb⟩

end HarmonicMap
