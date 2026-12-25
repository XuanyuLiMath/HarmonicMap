module

public import HarmonicMap.SixSphere.LastScalar
public import HarmonicMap.SixSphere.LinkScalars
public import HarmonicMap.SixSphere.StressFrame
public import HarmonicMap.SixSphere.CoreUses
public import HarmonicMap.SixSphere.StressScalar
public import HarmonicMap.SixSphere.CoreEven
public import HarmonicMap.SixSphere.LengthMoments

/-!
# The two last tests are admissible in the core inequality

`main.tex` lines 3700–3860. In the range of each row of the table the scalars of a stable link lie
in `LastRow.Region`, and the constants of the row satisfy the conditions of the core inequality.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))}
  {x : Fin 7 → ℝ}

/-- The part of `LastRow.Region` that does not depend on the row. -/
theorem lastRow_region (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hF : IsSingularFrame u e x) (h1 : (sixScalars u x).InitialBounds)
    (h13 : (sixScalars u x).ReducedBounds) (h17 : (sixScalars u x).SpreadBounds) {R : LastRow}
    (hlo : ∀ i, R.lo ≤ x i) (hhi : ∀ i, x i ≤ R.hi) (hd : spread x ≤ R.dm)
    (hT : correctionMass R.τ x ≤ R.Tm) : R.Region (sixHarmonics u x) := by
  have hs : 0 < firstHarmonicMass u := lt_trans (by norm_num) h1.s_gt
  have ht0 : 0 < linkEnergy u - 6 := h1.t_pos
  have ht : 6 < linkEnergy u := by linarith
  obtain ⟨b1, -, b3, b4, b5, -, b7, -, b9, -, -, b12, -, -, b15, -⟩ :=
    stress_scalar_bounds (D := sixHarmonics u x) h1 h13 (energy_gap hu)
  have hz : (sixHarmonics u x).z < 0.16 := h1.z_lt_of_Z₀_lt h17.Z₀_lt
  have hw : (1 - firstHarmonicMass u) / firstHarmonicMass u < 0.0236 := h17.w_lt
  rw [div_lt_iff₀ hs] at hw
  obtain ⟨hq, -⟩ := summable_eigenvalue_mul_q (x := x) hu ht
  have hU : 0 ≤ (sixHarmonics u x).U := tsum_nonneg fun i => hq _
  have hR₀ : 0 < (sixHarmonics u x).R₀ := (reducedScalar_relations hu x hs ht).2.2.2.2.2.2
  exact
    { z_pos := b1
      z_le := hz.le
      t_pos := ht0
      t_le := b12
      s_ge := show (0.9769 : ℝ) ≤ firstHarmonicMass u by linarith
      s_le := b4
      w_nonneg := b9
      w_le := h17.w_lt.le
      e_nonneg := b5
      Z₀_le := h17.Z₀_lt.le
      B_le := b15.trans b7
      sum_x := h1.sum_x
      lo_le := hlo
      le_hi := hhi
      spread_le := hd
      corr_le := hT
      v_nonneg := div_nonneg (by linarith [hq 2]) hR₀.le
      v_le := vStar_le_one hu hharm hF hs ht
      q_nonneg := hq
      U_nonneg := hU }

/-- The first row: all scalars allowed by (E.1), (E.13) and (E.17). -/
theorem rowI_region (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hF : IsSingularFrame u e x) (h1 : (sixScalars u x).InitialBounds)
    (h13 : (sixScalars u x).ReducedBounds) (h17 : (sixScalars u x).SpreadBounds) :
    rowI.Region (sixHarmonics u x) := by
  have hlo : ∀ i, 0.16 ≤ x i := fun i => (h17.lt_x i).le
  have hd : spread x ≤ 0.1176 := h17.spread_lt.le
  exact lastRow_region hu hharm hF h1 h13 h17 hlo (fun i => (h17.x_lt i).le) hd
    (correctionMass_le_I hlo h1.sum_x hd)

/-- The second row: `d < .08`. -/
theorem rowII_region (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hF : IsSingularFrame u e x) (h1 : (sixScalars u x).InitialBounds)
    (h13 : (sixScalars u x).ReducedBounds) (h17 : (sixScalars u x).SpreadBounds)
    (hd : spread x < 0.08) : rowII.Region (sixHarmonics u x) := by
  have hxi : ∀ i, |x i - 1| < 0.693 := fun i => by
    have h2 := sq_sub_one_le_spread h1.sum_x i
    refine abs_lt_of_sq_lt_sq ?_ (by norm_num)
    change (x i - 1) ^ 2 ≤ 6 * spread x at h2
    linarith
  have hlo : ∀ i, 0.307 ≤ x i := fun i => by linarith [(abs_lt.mp (hxi i)).1]
  have hhi : ∀ i, x i ≤ 1.693 := fun i => by linarith [(abs_lt.mp (hxi i)).2]
  exact lastRow_region hu hharm hF h1 h13 h17 hlo hhi hd.le
    (correctionMass_le_II hlo h1.sum_x hd.le)

/-- The bound (E.AX) for the tests with seven columns: `D_f = 58.25`. -/
theorem isLinearBound_six (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0.9769 ≤ firstHarmonicMass u) (hs1 : firstHarmonicMass u ≤ 1) (hx : x 0 ≤ 1.84)
    (hB : ‖sphereAverage u‖ ^ 2 ≤ 0.0036) : IsLinearBound u 6 58.25 := by
  have hs0 : 0 < firstHarmonicMass u := by linarith
  have hn2 := degreeMass_two_le hu
  refine isLinearBound_of_unit (c₀ := 3.8125) (by norm_num) (fun b hb => ?_) (by norm_num)
  have hax := energy_linear_ge hu hharm hb
  have hAb : ‖firstHarmonic u b‖ ^ 2 ≤ 1.84 := by
    have h1 := normSq_normalizedHarmonic_le hF hs0 b
    rw [hb, one_pow, mul_one] at h1
    have hAV : ‖firstHarmonic u b‖ ^ 2 = firstHarmonicMass u * ‖normalizedHarmonic u b‖ ^ 2 := by
      rw [normalizedHarmonic, smul_apply, norm_smul, mul_pow, norm_inv, Real.norm_eq_abs, inv_pow,
        sq_abs, Real.sq_sqrt hs0.le, ← mul_assoc, mul_inv_cancel₀ hs0.ne', one_mul]
    rw [hAV]
    calc firstHarmonicMass u * ‖normalizedHarmonic u b‖ ^ 2 ≤ 1 * 1.84 :=
          mul_le_mul hs1 (h1.trans hx) (sq_nonneg _) zero_le_one
      _ = 1.84 := one_mul _
  linarith

/-- The cross term of `V` and a diagonal correction, for `-ε ≤ p_i ≤ P - ε` (`main.tex` lines
3790–3800). -/
theorem cross_bound (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) {T : TestCoeffs}
    {P ε : ℝ} (hP : 0 < P) (hp : ∀ i, 0 ≤ T.p i + ε ∧ T.p i + ε ≤ P) (ξ : 𝔼 6) (y : 𝔼 k) :
    ⟪normalizedHarmonic u ξ, y⟫ * ⟪corrMap u e T ξ, y⟫
        - ⟪normalizedHarmonic u ξ, corrMap u e T ξ⟫ * ‖y‖ ^ 2
      ≤ (P / 4 - ε) * ⟪normalizedHarmonic u ξ, y⟫ ^ 2
        + ε * (‖normalizedHarmonic u ξ‖ ^ 2 * ‖y‖ ^ 2) := by
  obtain ⟨-, hx, -⟩ := normalized_frame hF hs
  obtain ⟨w1, w2⟩ := normSq_normalizedHarmonic_sourceDiag hF hs (fun i => T.p i + ε) ξ
  have hW : normalizedHarmonic u (sourceDiag e (fun i => T.p i + ε) ξ)
      = corrMap u e T ξ + ε • normalizedHarmonic u ξ := by
    have h1 : sourceDiag e (fun i => T.p i + ε) ξ = sourceDiag e T.p ξ + ε • ξ := by
      rw [← sourceDiag_const e ε ξ]
      simp only [sourceDiag_apply, ← Finset.sum_add_distrib, ← add_smul, ← add_mul]
    rw [h1, map_add, map_smul, corrMap, ContinuousLinearMap.comp_apply]
  rw [hW] at w1 w2
  generalize corrMap u e T ξ = Z at *
  generalize normalizedHarmonic u ξ = V at *
  have h1 : ‖Z + ε • V‖ ^ 2 ≤ P * ⟪V, Z + ε • V⟫ := by
    rw [w1, w2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h3 : 0 ≤ x i * ⟪e i, ξ⟫ ^ 2 := mul_nonneg (hx i) (sq_nonneg _)
    have h4 := mul_nonneg (mul_nonneg (hp i).1 (sub_nonneg.mpr (hp i).2)) h3
    linarith
  have h2 : ⟪Z + ε • V, y⟫ ^ 2 ≤ ‖Z + ε • V‖ ^ 2 * ‖y‖ ^ 2 := by
    have h3 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (Z + ε • V) y) 2
    rwa [sq_abs, mul_pow] at h3
  have h3 := h2.trans (mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖y‖))
  have h5 := sq_nonneg (P * ⟪V, y⟫ - 2 * ⟪Z + ε • V, y⟫)
  have e1 : ⟪V, Z + ε • V⟫ = ⟪V, Z⟫ + ε * ‖V‖ ^ 2 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have e2 : ⟪Z + ε • V, y⟫ = ⟪Z, y⟫ + ε * ⟪V, y⟫ := by
    rw [inner_add_left, real_inner_smul_left]
  rw [e1] at h3
  rw [e2] at h3 h5
  refine le_of_mul_le_mul_left ?_ hP
  linarith

/-- The size of the correction `p_i = τ (1 / x_i - 1)` in the two rows. -/
theorem lastRow_p_bounds {R : LastRow} (hR : R = rowI ∨ R = rowII) (hlo : ∀ i, R.lo ≤ x i)
    (hhi : ∀ i, x i ≤ R.hi) :
    (R = rowI → ∀ i, 0 ≤ (sevenTest R.τ x).p i + 0.015 ∧ (sevenTest R.τ x).p i + 0.015 ≤ 0.1725) ∧
    (R = rowII → ∀ i, 0 ≤ (sevenTest R.τ x).p i + 0.02 ∧ (sevenTest R.τ x).p i + 0.02 ≤ 0.128) := by
  have key : ∀ {a b y : ℝ}, 0 < a → a ≤ y → y ≤ b → 1 / b ≤ 1 / y ∧ 1 / y ≤ 1 / a :=
    fun ha h1 h2 => ⟨one_div_le_one_div_of_le (lt_of_lt_of_le ha h1) h2,
      one_div_le_one_div_of_le ha h1⟩
  constructor
  · rintro rfl i
    have h1 : (0.16 : ℝ) ≤ x i := hlo i
    have h2 : x i ≤ 1.84 := hhi i
    obtain ⟨h3, h4⟩ := key (by norm_num) h1 h2
    change 0 ≤ 0.030 * (1 / x i - 1) + 0.015 ∧ 0.030 * (1 / x i - 1) + 0.015 ≤ 0.1725
    norm_num at h3 h4 ⊢
    constructor
    · linarith
    · linarith
  · rintro rfl i
    have h1 : (0.307 : ℝ) ≤ x i := hlo i
    have h2 : x i ≤ 1.693 := hhi i
    obtain ⟨h3, h4⟩ := key (by norm_num) h1 h2
    change 0 ≤ 0.0475 * (1 / x i - 1) + 0.02 ∧ 0.0475 * (1 / x i - 1) + 0.02 ≤ 0.128
    norm_num at h3 h4 ⊢
    constructor
    · linarith
    · linarith

/-- The cross term of `V` and the correction for the two last tests (`main.tex` lines
3790–3800). -/
theorem lastRow_cross (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) {R : LastRow}
    (hR : R = rowI ∨ R = rowII) (hlo : ∀ i, R.lo ≤ x i) (hhi : ∀ i, x i ≤ R.hi) :
    ∀ ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin 7)) 1, ∀ y : EuclideanSpace ℝ (Fin (k + 1)),
      10.5 * (sevenTest R.τ x).a * ((sevenTest R.τ x).r - 1)
          * (⟪normalizedHarmonic u ξ, y⟫ * ⟪corrMap u e (sevenTest R.τ x) ξ, y⟫
            - ⟪normalizedHarmonic u ξ, corrMap u e (sevenTest R.τ x) ξ⟫ * ‖y‖ ^ 2)
        ≤ R.cD * ⟪normalizedHarmonic u ξ, y⟫ ^ 2 + R.cE * ‖y‖ ^ 2 := by
  intro ξ hξ y
  have hc : 10.5 * (sevenTest R.τ x).a * ((sevenTest R.τ x).r - 1) = 31.5 := by
    norm_num [sevenTest]
  rw [hc]
  have hV : ‖normalizedHarmonic u ξ‖ ^ 2 ≤ R.hi := by
    have h1 := normSq_normalizedHarmonic_le hF hs ξ
    rw [mem_sphere_zero_iff_norm.mp hξ, one_pow, mul_one] at h1
    exact h1.trans (hhi 0)
  have hVy := mul_le_mul_of_nonneg_right hV (sq_nonneg ‖y‖)
  have hy := sq_nonneg ‖y‖
  have hα := sq_nonneg (⟪normalizedHarmonic u ξ, y⟫ : ℝ)
  obtain ⟨p1, p2⟩ := lastRow_p_bounds hR hlo hhi
  rcases hR with rfl | rfl
  · have h := cross_bound hF hs (T := sevenTest rowI.τ x) (P := 0.1725) (ε := 0.015)
      (by norm_num) (p1 rfl) ξ y
    change _ ≤ (1.84 : ℝ) * _ at hVy
    change _ ≤ (0.89 : ℝ) * _ + 0.87 * _
    linarith
  · have h := cross_bound hF hs (T := sevenTest rowII.τ x) (P := 0.128) (ε := 0.02)
      (by norm_num) (p2 rfl) ξ y
    change _ ≤ (1.693 : ℝ) * _ at hVy
    change _ ≤ (0.38 : ℝ) * _ + 1.067 * _
    linarith

/-- The quadratic form in the slopes for the two last tests. -/
theorem lastRow_quad {R : LastRow} (hR : R = rowI ∨ R = rowII) {D : SixHarmonics}
    (h : R.Region D) :
    ∃ Amin ω' : ℝ, 0 < Amin ∧ 0 ≤ ω' ∧
      (∀ i, Amin ≤ (R.core D.x D).Af + 24.5 * R.β * 1 * 6 * (sevenTest R.τ D.x).p i) ∧
      (1 + ω') * (R.β * 1 * 8.4 + R.Dm') ^ 2 / Amin
        ≤ R.DF - 26.25 * (R.core D.x D).L₀ - R.Dm' ∧
      (0 < ω' ∧ (1 + 1 / ω') * (R.β * 1 * 28) ^ 2 * (4 * correctionMass R.τ D.x / 21) / Amin
        ≤ R.CZ) := by
  obtain ⟨p1, p2⟩ := lastRow_p_bounds hR h.lo_le h.le_hi
  have hT := h.corr_le
  rw [LastRow.core_Af, LastRow.core_L₀]
  rcases hR with rfl | rfl
  · refine ⟨13.92, 1 / 10, by norm_num, by norm_num, fun i => ?_, ?_, by norm_num, ?_⟩
    · have := (p1 rfl i).1
      simp only [rowI] at this ⊢
      linarith
    · simp only [rowI]
      norm_num
    · simp only [rowI] at hT ⊢
      rw [div_le_iff₀ (by norm_num)]
      norm_num at hT ⊢
      linarith
  · refine ⟨16, 1 / 10, by norm_num, by norm_num, fun i => ?_, ?_, by norm_num, ?_⟩
    · have := (p2 rfl i).1
      simp only [rowII] at this ⊢
      linarith
    · simp only [rowII]
      norm_num
    · simp only [rowII] at hT ⊢
      rw [div_le_iff₀ (by norm_num)]
      norm_num at hT ⊢
      linarith

/-- The cost of the variance for the two last tests. -/
theorem lastRow_variance (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    {R : LastRow} (hR : R = rowI ∨ R = rowII) (h : R.Region (sixHarmonics u x)) :
    ∃ Vφ : ℝ, 0 ≤ Vφ ∧ lengthVariance x (R.core x (sixHarmonics u x)).rφ ≤ Vφ ∧
      ((R.core x (sixHarmonics u x)).W * √Vφ + 2 * R.β * 1.55 * (sevenTest R.τ x).Yc
        * √(correctionMass R.τ x / (7 * firstHarmonicMass u))) ^ 2 ≤ 4 * 6 * R.Vc := by
  have hd0 : 0 ≤ spread x := div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)
  have hd : spread x ≤ 0.1176 := by
    have h1 : spread x ≤ R.dm := h.spread_le
    rcases hR with rfl | rfl
    · exact h1
    · exact h1.trans (by norm_num [rowII])
  have hhi : ∀ i, x i ≤ 1.84 := fun i => by
    have h1 : x i ≤ R.hi := h.le_hi i
    rcases hR with rfl | rfl
    · exact h1
    · exact h1.trans (by norm_num [rowII])
  have hμ0 := lengthMean_pos hF hs
  obtain ⟨w1, w2⟩ := lengthWeight_quotient hu hharm hF hs ht (by linarith)
  have hy : √(1 + 2 * spread x / 9) ≤ 1.013 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  obtain ⟨r1, r2⟩ := LastRow.core_rphi (x := x) (D := sixHarmonics u x) hR hμ0
    (lengthMean_mem hF hs).2.2 ((div_le_iff₀ hμ0).mp w1) (w2.trans hy)
  have hrφ : (R.core x (sixHarmonics u x)).rφ
      = (28 * (R.core x (sixHarmonics u x)).G * lengthMean x + (R.core x (sixHarmonics u x)).Lc
        * (lengthWeight (firstHarmonicMass u) x / √(firstHarmonicMass u)))
          / (2 * (R.core x (sixHarmonics u x)).W) := by
    rw [Core.rφ, mul_div_assoc (R.core x (sixHarmonics u x)).Lc]
    rfl
  rw [← hrφ] at r1 r2
  refine ⟨0.0136 * spread x, by positivity, (lengthVariance_le (normalized_frame hF hs).2.1 h.sum_x
    (fun i => (hhi i).trans (by norm_num)) (by linarith)).2.2.1 _ r1 r2 hd, ?_⟩
  rw [sevenTest_Yc]
  exact LastRow.core_variance hR h

/-- The reciprocal in the trace, exactly. -/
theorem lastRow_reciprocal {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h1 : 0 < 1 - 8 / 27 * t)
    (h2 : 0 < 1 - 13 / 54 * (t / s)) :
    1 / (1 - 13 / 54 * (t / s)) + t / (1 - 8 / 27 * t) / (18 * (1 - 13 / 54 * (t / s)))
        * (1 - 18 * ((1 - s) / s / (t / s)))
      = 1 / (1 + (1 - s) / s - 8 / 27 * (t / s)) := by
  have e1 : (1 - s) / s / (t / s) = (1 - s) / t := by
    field_simp
  have e2 : 1 + (1 - s) / s - 8 / 27 * (t / s) = (1 - 8 / 27 * t) / s := by
    field_simp
    ring
  have h3 : 0 < s - 13 / 54 * t := by
    have h4 := mul_pos h2 hs
    have h5 : (1 - 13 / 54 * (t / s)) * s = s - 13 / 54 * t := by field_simp
    linarith
  have e3 : 1 - 13 / 54 * (t / s) = (s - 13 / 54 * t) / s := by field_simp
  rw [e1, e2, e3]
  have h4 : 18 * (1 - 8 / 27 * t) + t - 18 * (1 - s) = 18 * (s - 13 / 54 * t) := by ring
  generalize 1 - 8 / 27 * t = A at *
  generalize s - 13 / 54 * t = p at *
  have h5 : 1 / (p / s) + t / A / (18 * (p / s)) * (1 - 18 * ((1 - s) / t))
      = s * (18 * A + t - 18 * (1 - s)) / (18 * A * p) := by
    field_simp
    ring
  rw [h5, h4]
  field_simp

/-- The constants of the two last tests are admissible in the core inequality. -/
theorem lastRow_admissible (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) {R : LastRow}
    (hR : R = rowI ∨ R = rowII) (h : R.Region (sixHarmonics u x)) :
    (R.core x (sixHarmonics u x)).Admissible u e := by
  have ht0 : 0 < linkEnergy u - 6 := h.t_pos
  have hs1 : firstHarmonicMass u ≤ 1 := h.s_le
  have hs2 : 0.9769 ≤ firstHarmonicMass u := h.s_ge
  have htz : linkEnergy u - 6 ≤ 0.16 := h.t_le.trans h.z_le
  have hz : (sixHarmonics u x).z ≤ 0.16 := h.z_le
  have hx := (normalized_frame hF hs).2.1
  have hd0 : 0 ≤ spread x := div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)
  have hhi : ∀ i, x i ≤ R.hi := h.le_hi
  have hlo : ∀ i, R.lo ≤ x i := h.lo_le
  have hd : spread x ≤ R.dm := h.spread_le
  have hlo0 : ∀ i, 0 < x i := fun i => by
    refine lt_of_lt_of_le ?_ (hlo i)
    rcases hR with rfl | rfl <;> norm_num [rowI, rowII]
  have hx0 : x 0 ≤ 1.84 := (hhi 0).trans (by rcases hR with rfl | rfl <;> norm_num [rowI, rowII])
  have hβ : 0 < R.β := by rcases hR with rfl | rfl <;> norm_num [rowI, rowII]
  have hLc := LastRow.core_Lc (x := x) R (sixHarmonics u x)
  have hG := LastRow.core_G (x := x) R (sixHarmonics u x)
  have hL := LastRow.core_L₀ (x := x) R (sixHarmonics u x)
  have hJ := LastRow.core_JStar (x := x) R (sixHarmonics u x)
  have hDH := LastRow.core_DH (x := x) R (sixHarmonics u x)
  have hDm := LastRow.core_Dm (x := x) R (sixHarmonics u x)
  refine
    { β_pos := hβ
      σ_pos := show (0 : ℝ) < 6 by norm_num
      κ_pos := show 0 < R.κ by rcases hR with rfl | rfl <;> norm_num [rowI, rowII]
      r_ge := show (2 : ℝ) ≤ 6 by norm_num
      a_nonneg := show (0 : ℝ) ≤ 0.60 by norm_num
      c_nonneg := show (0 : ℝ) ≤ 1.55 by norm_num
      add_eq := show (0.60 : ℝ) + 0.40 = 1 by norm_num
      G_pos := by rw [hG]; rcases hR with rfl | rfl <;> norm_num [rowI, rowII]
      L₀_le := by rw [hL, hJ]; linarith
      Dm'_nonneg := show 0 ≤ R.Dm' by rcases hR with rfl | rfl <;> norm_num [rowI, rowII]
      Dm'_le := by
        rw [hDm]
        change R.Dm' ≤ _
        rcases hR with rfl | rfl <;> norm_num [rowI, rowII]
      DH_le := by
        rw [hDH]
        change _ ≤ R.DF
        rcases hR with rfl | rfl <;> norm_num [rowI, rowII]
      Dp_ne := ?_
      C_moment := ?_
      paid := ?_
      reciprocal := ?_
      linear := isLinearBound_six hu hharm hF hs2 hs1 hx0 h.B_le
      η_nonneg := show 0 ≤ R.τ by rcases hR with rfl | rfl <;> norm_num [rowI, rowII]
      diag := fun i => ?_
      mix := ?_
      cross := lastRow_cross hF hs hR hlo hhi
      quad := ?_
      variance := lastRow_variance hu hharm hF hs ht hR h }
  · change (sevenTest R.τ x).Dp (linkEnergy u - 6) ≠ 0
    rw [sevenTest_Dp]
    linarith
  · change IsInverseMomentConstant (firstHarmonicMass u) x R.C
    have hT := inverseMomentConstant_table hx h.sum_x (s := firstHarmonicMass u)
    rcases hR with rfl | rfl
    · exact hT.2.2.2.2.1 (fun i => ⟨hlo i, hhi i⟩) hd hs2
    · exact hT.2.2.2.2.2 (fun i => ⟨hlo i, hhi i⟩) hd hs2
  · change 0 ≤ (R.core x (sixHarmonics u x)).G / R.C - (R.core x (sixHarmonics u x)).Lc ^ 2
      * (sixHarmonics u x).vStar / (32 * R.κ)
    rw [hG, hLc]
    have hv : (sixHarmonics u x).vStar ≤ 1 := h.v_le
    rcases hR with rfl | rfl
    · simp only [rowI]
      rw [sub_nonneg, div_le_div_iff₀ (by norm_num) (by norm_num)]
      linarith
    · simp only [rowII]
      rw [sub_nonneg, div_le_div_iff₀ (by norm_num) (by norm_num)]
      linarith
  · refine le_of_eq ?_
    change 1 / (1 - 13 / 54 * (sixHarmonics u x).z) + (linkEnergy u - 6)
        / (1 - 8 / 27 * (linkEnergy u - 6)) / (18 * (1 - 13 / 54 * (sixHarmonics u x).z))
        * (1 - 18 * ((sixHarmonics u x).w / (sixHarmonics u x).z))
      = 1 / (1 + (sixHarmonics u x).w - (sevenTest R.τ x).τ * (sixHarmonics u x).z)
    rw [sevenTest_τ]
    exact lastRow_reciprocal hs ht0 (show 0 < 1 - 8 / 27 * (linkEnergy u - 6) by linarith)
      (show 0 < 1 - 13 / 54 * (sixHarmonics u x).z by linarith)
  · change x i * (R.τ * (1 / x i - 1)) = R.τ * (1 - x i)
    have := (hlo0 i).ne'
    field_simp
  · change R.τ * (4.5 * (0.60 * (14 / 9) + 0.40) - 2 * 0.60 * (6 - 1)) = 0
    norm_num
  · obtain ⟨A, ω', q1, q2, q3, q4, q5⟩ := lastRow_quad hR h
    refine ⟨A, ω', q1, q2, q3, ?_, Or.inr ?_⟩
    · change (1 + ω') * (R.β * 1 * (sevenTest R.τ x).K₁ + R.Dm') ^ 2 / A ≤ _
      rw [sevenTest_K₁]; exact q4
    · change 0 < ω' ∧ (1 + 1 / ω') * (R.β * 1 * (sevenTest R.τ x).KZ) ^ 2
        * (4 * (sevenTest R.τ x).correction x / 21) / A ≤ _
      rw [sevenTest_KZ, sevenTest_correction]; exact q5

end HarmonicMap
