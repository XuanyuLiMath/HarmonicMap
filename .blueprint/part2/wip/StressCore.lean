module

public import P2.StressMean
public import P2.StressGain
public import P2.StressRows
public import P2.AxisEnergy
public import P2.StressColumn
public import P2.StressEven
public import HarmonicMap.SixSphere.AngularInverse

/-!
# The comparison for the stress test

`main.tex` lines 1987–2288. The constants of the stress test are admissible in the core inequality
(E.12). With the trace of the test and the inequality for the third harmonic this gives, for the
weights `β = .28` and `β = .39`, one inequality between `z`, `m = d / z`, `e_*` and the smallest
`x_i`.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))}
  {x : Fin 7 → ℝ}

/-- `0 < ∫ φ`. -/
theorem lengthMean_pos (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) :
    0 < lengthMean x := by
  have cV : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => ‖normalizedHarmonic u ξ‖ :=
    ((normalizedHarmonic u).continuous.comp continuous_subtype_val).norm
  have h1 : ∫ ξ, ‖normalizedHarmonic u (ξ : 𝔼 6)‖ ^ 2 ∂(sphereMeasure (𝔼 6))
      ≤ ∫ ξ, ‖normalizedHarmonic u‖ * ‖normalizedHarmonic u (ξ : 𝔼 6)‖
        ∂(sphereMeasure (𝔼 6)) := by
    refine integral_mono (integrable_sphere_of_continuous 6 _ (cV.pow 2))
      (integrable_sphere_of_continuous 6 _ (continuous_const.mul cV)) fun ξ => ?_
    have h2 := (normalizedHarmonic u).le_opNorm (ξ : 𝔼 6)
    rw [mem_sphere_zero_iff_norm.mp ξ.2, mul_one] at h2
    have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg (normalizedHarmonic u (ξ : 𝔼 6)))
    beta_reduce
    rw [sq]
    exact h3
  rw [integral_const_mul, (lengthMean_mem hF hs).1, ← (length_moments hF hs).1] at h1
  exact pos_of_mul_pos_right (zero_lt_one.trans_le h1) (norm_nonneg _)

/-- The bounds (E.INV) for the angular weight `a_*`, divided by `√s`. -/
theorem lengthWeight_quotient (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hd : spread x ≤ 1.35) :
    1 / lengthMean x ≤ lengthWeight (firstHarmonicMass u) x / √(firstHarmonicMass u) ∧
      lengthWeight (firstHarmonicMass u) x / √(firstHarmonicMass u) ≤ 1 + spread x / 9 := by
  obtain ⟨⟨h1, h2⟩, -⟩ := angular_inverse_estimates hu hharm hF hs ht hd
  have hq : 0 < √(firstHarmonicMass u) := Real.sqrt_pos.mpr hs
  have hd0 : 0 ≤ spread x := div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)
  constructor
  · rw [le_div_iff₀ hq]
    exact (le_of_eq (by ring)).trans h1
  · rw [div_le_iff₀ hq, mul_comm]
    refine h2.trans ?_
    rw [Real.sqrt_mul hs.le]
    refine mul_le_mul_of_nonneg_left ?_ hq.le
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith

/-- `v_* ≤ 1`. -/
theorem vStar_le_one (hu : IsSmoothLink 6 k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (hF : IsSingularFrame u e x) (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    (sixHarmonics u x).vStar ≤ 1 := by
  have h1 := (angular_energy_estimates hu hharm hF hs ht).2.1
  have h2 : 0 ≤ (∫ ξ, ‖oddPart u ξ - firstHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
      / (linkEnergy u - 6) :=
    div_nonneg (integral_nonneg fun ξ => sq_nonneg _) (by linarith)
  have h3 : 0 < (sixHarmonics u x).R₀ := (reducedScalar_relations hu x hs ht).2.2.2.2.2.2
  have h4 : 0 ≤ (sixHarmonics u x).R₀ * (1 - (sixHarmonics u x).vStar) := by linarith
  have h5 := nonneg_of_mul_nonneg_right h4 h3
  linarith

/-- The quadratic form in the slopes for the stress test. -/
private theorem stress_quad {β δ : ℝ} (hβ : 0 < β) {p : Fin 7 → ℝ} {Tp : ℝ}
    (hp : ∀ i, -0.0064 ≤ p i) (hT : Tp ≤ 0.0448 * δ * 0.20) (hδ : δ ≤ 0.16) :
    ∃ Amin ω' : ℝ, 0 < Amin ∧ 0 ≤ ω' ∧
      (∀ i, Amin ≤ 39.58005 * β + 24.5 * β * 1 * 7 * p i) ∧
      (1 + ω') * (β * 1 * 7.91 + 3 * β) ^ 2 / Amin
        ≤ 16.3 * β - 26.25 * (0.37632 * β) - 3 * β ∧
      (0 < ω' ∧ (1 + 1 / ω') * (β * 1 * 31.375) ^ 2 * (4 * Tp / 21) / Amin ≤ 0.078 * β) := by
  refine ⟨38.4 * β, 1 / 10, by positivity, by norm_num, fun i => ?_, ?_, by norm_num, ?_⟩
  · have := mul_le_mul_of_nonneg_left (hp i) hβ.le
    linarith
  · rw [div_le_iff₀ (by positivity)]
    have h : 0 ≤ β ^ 2 := sq_nonneg β
    linarith
  · rw [div_le_iff₀ (by positivity)]
    have h1 : β ^ 2 * Tp ≤ β ^ 2 * 0.0014336 :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg β)
    have h : 0 ≤ β ^ 2 := sq_nonneg β
    norm_num
    linarith

/-- The constants of the stress test are admissible in the core inequality. -/
theorem stressCore_admissible (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (hF : IsSingularFrame u e x)
    (h1 : (sixScalars u x).InitialBounds) (h13 : (sixScalars u x).ReducedBounds) {β : ℝ}
    (hβ : β = 0.28 ∨ β = 0.39) :
    (stressCore β (sixHarmonics u x)).Admissible u e := by
  obtain ⟨hs, ht, -⟩ := initial_scalars h1
  have ht6 : 6 < linkEnergy u := by linarith
  have hgap := energy_gap (x := x) hu
  obtain ⟨b1, b2, b3, b4, b5, -, -, -, b9, b10, -, b12, -, -, -, -, -, -, -, -⟩ :=
    stress_scalar_bounds (D := sixHarmonics u x) h1 h13 hgap
  have b3' : 0.9557 ≤ firstHarmonicMass u := b3
  have b4' : firstHarmonicMass u ≤ 1 := b4
  have b12' : linkEnergy u - 6 ≤ (sixHarmonics u x).z := b12
  have hw1 : (sixHarmonics u x).w < 0.0463 := h13.w_lt
  have hX : x 0 < 1.95 := h13.X_lt
  have hd : spread x < 0.20 := h13.spread_lt
  have hd0 : 0 ≤ spread x := div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)
  have hx : ∀ i, 0 ≤ x i := h1.x_nonneg
  have hsum : ∑ i, x i = 7 := h1.sum_x
  have hX' : ∀ i, x i ≤ 1.95 := fun i => (hF.antitone (Fin.zero_le i)).trans hX.le
  obtain ⟨hδ0, hδ1, hδx, -, hp⟩ := stress_axis hx hF.antitone hX rfl
  obtain ⟨-, p2, -, -⟩ := stress_sums hx hF.antitone hsum hX rfl hd.le
  obtain ⟨-, -, m3, m4⟩ := stress_matrix_bounds hF hs hx hF.antitone hsum hX rfl hd.le
  have hβ0 : 0 < β := by rcases hβ with rfl | rfl <;> norm_num
  obtain ⟨-, eC, -, eC₁, -, -, -, -, -, eτ, eδ, -, -, -, eK₁, eKZ, -, eDp⟩ := stressTest_consts x
  obtain ⟨hG, -, hL, hJ, -, -, hDH, hDm, hAf, -, -⟩ := stressCore_fields β (sixHarmonics u x)
  have hB : ‖sphereAverage u‖ ^ 2 ≤ 0.0036 := by
    have h2 : ‖sphereAverage u‖ ^ 2 / firstHarmonicMass u < 0.0036 := h13.mean_lt
    rw [div_lt_iff₀ hs] at h2
    linarith
  have hB0 : 0 ≤ ‖sphereAverage u‖ ^ 2 := sq_nonneg _
  have hn2 := degreeMass_two_le hu
  have hGpos : 0 < (stressCore β (sixHarmonics u x)).G := by
    rw [hG]
    have h2 : β * (2607 / 280 * (0.08 * min (x 6) 0.16)) ≤ β * (2607 / 280 * (0.08 * 0.16)) :=
      mul_le_mul_of_nonneg_left (by linarith) hβ0.le
    change 0 < 0.36 + β * (0.958632 - 2607 / 280 * (0.08 * min (x 6) 0.16))
    linarith
  have hTp : (stressTest x).correction x ≤ 0.0448 * min (x 6) 0.16 * spread x := p2
  have hTp1 : 0.0448 * min (x 6) 0.16 * spread x ≤ 0.0448 * min (x 6) 0.16 * 0.20 :=
    mul_le_mul_of_nonneg_left hd.le (by positivity)
  have hpi : ∀ i, -0.0064 ≤ (stressTest x).p i := fun i =>
    (stress_scalar hδ0 hδ1 (hδx i) (hX' i) (hp i).1).1
  obtain ⟨w1, w2⟩ := lengthWeight_quotient hu hharm hF hs ht6 (by linarith)
  obtain ⟨r1, r2⟩ := stress_rφ_bounds (D := sixHarmonics u x) h1 (lengthMean_pos hF hs)
    (lengthMean_mem hF hs).2.2 w1 w2 hd.le hβ
  refine
    { β_pos := hβ0
      σ_pos := show (0 : ℝ) < 5 by norm_num
      κ_pos := show 0 < 36 * β by positivity
      r_ge := show (2 : ℝ) ≤ 7 by norm_num
      a_nonneg := show (0 : ℝ) ≤ 0.56 by norm_num
      c_nonneg := show (0 : ℝ) ≤ 1.55 by norm_num
      add_eq := show (0.56 : ℝ) + 0.44 = 1 by norm_num
      G_pos := hGpos
      L₀_le := by rw [hL, hJ]; linarith
      Dm'_nonneg := show 0 ≤ 3 * β by positivity
      Dm'_le := by rw [hDm]; change 3 * β ≤ _; linarith
      DH_le := by rw [hDH]; change _ ≤ 16.3 * β; linarith
      Dp_ne := ?_
      C_moment := ?_
      paid := (stress_projectionCost_paid (vStar_le_one hu hharm hF hs ht6) hβ).2
      reciprocal := ?_
      linear := isLinearBound_seven hu hharm hF hs ?_ hB (by linarith)
      η_nonneg := show 0 ≤ 0.08 * min (x 6) 0.16 by positivity
      diag := fun i => (hp i).2
      mix := ?_
      cross := stress_cross u e x m3 m4
      quad := ?_
      variance := stress_variance (D := sixHarmonics u x) hx hsum (fun i => (hX' i).trans
        (by norm_num)) hd.le b3 r1 r2 ?_ hβ }
  · change (stressTest x).Dp (linkEnergy u - 6) ≠ 0
    rw [eDp]
    have : linkEnergy u - 6 < 0.32 := b12'.trans_lt b2
    linarith
  · exact (inverseMomentConstant_table hx hsum).2.2.2.1 hX' hd.le
      (show (0.955 : ℝ) ≤ firstHarmonicMass u by linarith)
  · -- the tangent of the reciprocal
    change 1 + 61 / 198 * (sixHarmonics u x).z + (sixHarmonics u x).z / 18
        * (1 - 18 * ((sixHarmonics u x).w / (sixHarmonics u x).z))
      ≤ 1 / (1 + (sixHarmonics u x).w - (stressTest x).τ * (sixHarmonics u x).z)
    rw [eτ]
    have h2 : (sixHarmonics u x).w / (sixHarmonics u x).z * (sixHarmonics u x).z
        = (sixHarmonics u x).w := div_mul_cancel₀ _ b1.ne'
    generalize (sixHarmonics u x).w / (sixHarmonics u x).z = q at h2 ⊢
    rw [le_div_iff₀ (by linarith)]
    have h3 := sq_nonneg (4 / 11 * (sixHarmonics u x).z - (sixHarmonics u x).w)
    have h4 : 1 + 61 / 198 * (sixHarmonics u x).z + (sixHarmonics u x).z / 18 * (1 - 18 * q)
        = 1 + (4 / 11 * (sixHarmonics u x).z - (sixHarmonics u x).w) := by
      linear_combination -h2
    rw [h4]
    linarith
  · calc firstHarmonicMass u * x 0 ≤ 1 * 1.95 :=
          mul_le_mul b4' hX.le (hx 0) zero_le_one
      _ = 1.95 := one_mul _
  · change 0.08 * min (x 6) 0.16 * (4.5 * (0.56 * (79 / 42) + 0.44) - 2 * 0.56 * (7 - 1)) = 0
    norm_num
  · obtain ⟨A, ω', q1, q2, q3, q4, q5⟩ := stress_quad (δ := min (x 6) 0.16) hβ0 hpi
      (hTp.trans hTp1) hδ1
    refine ⟨A, ω', q1, q2, fun i => ?_, ?_, Or.inr ?_⟩
    · rw [hAf]; exact q3 i
    · rw [hL]
      change (1 + ω') * (β * 1 * (stressTest x).K₁ + 3 * β) ^ 2 / A ≤ _
      rw [eK₁]; exact q4
    · change 0 < ω' ∧ (1 + 1 / ω') * (β * 1 * (stressTest x).KZ) ^ 2
        * (4 * (stressTest x).correction x / 21) / A ≤ _
      rw [eKZ]; exact q5
  · refine hTp.trans ?_
    have h2 : 0.0448 * min (x 6) 0.16 * spread x ≤ 0.0448 * 0.16 * spread x :=
      mul_le_mul_of_nonneg_right (by linarith) hd0
    exact h2.trans (le_of_eq (by norm_num; rfl))

/-- **The comparison for the stress test** (`main.tex` lines 2270–2288): for `β = .28`, and for
`β = .39` when `d < .1176`, with `δ = min (x_7, .16)`. -/
theorem stress_comparison (hk : 7 ≤ k) (hu : IsStableLink 6 k u) (hF : IsSingularFrame u e x)
    (h1 : (sixScalars u x).InitialBounds) (h13 : (sixScalars u x).ReducedBounds) {β Ke : ℝ}
    (hβ : β = 0.28 ∧ Ke = 0 ∨ β = 0.39 ∧ Ke = 4 ∧ spread x < 0.1176) :
    β * (1.7131 + 1.493 * (sixHarmonics u x).z - 0.04752 / (sixHarmonics u x).z) - 0.66
        + (0.852 + 0.308 * spreadGain x - 0.02 * (sixHarmonics u x).z
            - β * (2.539176 + 0.958632 * (sixHarmonics u x).z / 18)) * (sixHarmonics u x).m
        + β * min (x 6) 0.16 * (0.71 + 0.65 * (sixHarmonics u x).m)
        + 0.11 * min (x 6) 0.16 * (sixHarmonics u x).m + Ke * (sixHarmonics u x).eStar ≤ 0 := by
  obtain ⟨hs, ht, -⟩ := initial_scalars h1
  have ht6 : 6 < linkEnergy u := by linarith
  have hu' : IsSmoothLink 6 k u := hu.toIsSmoothLink
  have hgap := energy_gap (x := x) hu'
  have hX : x 0 < 1.95 := h13.X_lt
  have hd : spread x < 0.20 := h13.spread_lt
  have hβ' : β = 0.28 ∨ β = 0.39 := hβ.imp And.left And.left
  have hβ0 : 0 < β := by rcases hβ' with rfl | rfl <;> norm_num
  have hadm := stressCore_admissible hu' hu.harmonic hF h1 h13 hβ'
  have hcore := core_comparison hu' hu.harmonic hF hs ht6 (by linarith) (T := stressTest x)
    (P := stressParams β (sixHarmonics u x)) hadm
  have htr : 0 ≤ β * testTrace u e x (stressTest x) / (linkEnergy u - 6) :=
    div_nonneg (mul_nonneg hβ0.le (stressTest_trace_nonneg hk hu hF h1 h13)) ht.le
  have hS := stressSum_le hu' hu.harmonic hF h1 h13
  have hgain := stress_gain hu' hu.harmonic hF h1 h13 hβ0.le
  have hmean := stress_meanCoeff_ge (D := sixHarmonics u x) h1 h13 hgap
    (hβ.imp id fun h => ⟨h.1, h.2.1⟩)
  have he : 0 ≤ (sixHarmonics u x).eStar := div_nonneg h1.B_nonneg ht.le
  have hmean' := mul_le_mul_of_nonneg_right hmean he
  have hproj := (stress_projectionCost_paid (vStar_le_one hu' hu.harmonic hF hs ht6) hβ').1
  have heven := stress_even_nonneg hu' hu.harmonic hF h1 h13 (hβ.imp And.left fun h => ⟨h.1, h.2.2⟩)
  have hrO : 0 ≤ (sixHarmonics u x).rOdd := (even_degree_identity (x := x) hu' hs ht6).2.2.2.2
  obtain ⟨g1, g2⟩ := stress_G_H_bounds (D := sixHarmonics u x) h1 h13 hgap
  have hH : 0.2235 ≤ (stressCore β (sixHarmonics u x)).H := by
    rcases hβ with ⟨rfl, -⟩ | ⟨rfl, -, h3⟩
    · linarith [g1.2.2.1]
    · linarith [(g2 h3.le).2.2.1]
  have hodd : 0 ≤ ((stressCore β (sixHarmonics u x)).H - 0.10 - 0.13 * (x 0 - 1))
      * (sixHarmonics u x).rOdd := mul_nonneg (by linarith) hrO
  obtain ⟨-, -, -, -, -, -, -, -, -, hF₀, hF₁⟩ := stressCore_fields β (sixHarmonics u x)
  have hz : 0 < (sixHarmonics u x).z := div_pos ht hs
  have hF0 : β * (1.7131 + 1.493 * (sixHarmonics u x).z - 0.04752 / (sixHarmonics u x).z)
      ≤ β * (stressCore β (sixHarmonics u x)).F₀ := by
    refine mul_le_mul_of_nonneg_left ?_ hβ0.le
    rw [hF₀]
    linarith
  have hsum : (stressCore β (sixHarmonics u x)).sum
        (fun j => contractionCost u j / (linkEnergy u - 6))
      = β * (stressCore β (sixHarmonics u x)).F₀ - 0.66
        + (0.852 + 0.308 * spreadGain x - 0.02 * (sixHarmonics u x).z
          - β * (stressCore β (sixHarmonics u x)).F₁) * (sixHarmonics u x).m
        + ((stressCore β (sixHarmonics u x)).H - 0.10 - 0.13 * (x 0 - 1)) * (sixHarmonics u x).rOdd
        + ((stressCore β (sixHarmonics u x)).meanCoeff - (stressCore β (sixHarmonics u x)).P.κ
            * (sixHarmonics u x).t * (sixHarmonics u x).R₀ - (stressCore β (sixHarmonics u x)).P.σ
            - (stressCore β (sixHarmonics u x)).P.β * (stressCore β (sixHarmonics u x)).P.cE)
          * (sixHarmonics u x).eStar
        - (stressCore β (sixHarmonics u x)).projectionCost
        - ((stressCore β (sixHarmonics u x)).P.Vc + β * (stressCore β (sixHarmonics u x)).P.cE
          + (stressCore β (sixHarmonics u x)).P.CZ)
          * ((sixHarmonics u x).q 2 + (sixHarmonics u x).U)
        + (stressCore β (sixHarmonics u x)).Q₂ * (sixHarmonics u x).q 2
        - 21 * (stressCore β (sixHarmonics u x)).G * lengthVariance x 1 * (sixHarmonics u x).U
        + (∑' i : ℕ, (stressCore β (sixHarmonics u x)).tail
          (fun j => contractionCost u j / (linkEnergy u - 6)) (2 * i + 4))
        + ∑' i : ℕ, (stressCore β (sixHarmonics u x)).A (2 * i + 2)
          * (sixHarmonics u x).N (2 * i + 2) := rfl
  have hcore' : (stressCore β (sixHarmonics u x)).sum
        (fun j => contractionCost u j / (linkEnergy u - 6))
      + β * (5.25 * ((stressTest x).r - 1) * oddReserve u e (stressTest x)
          - diagSquare u e x (stressTest x)) / (linkEnergy u - 6)
      + β * (0.08 * min (x 6) 0.16) * (5 * (stressTest x).ρ
            * (1 + (1 + (sixHarmonics u x).w) * (sixHarmonics u x).m)
          + 2 * (stressTest x).a * ((stressTest x).r - 1) * ((sixHarmonics u x).m
            - (1 - x 6) * ((sixHarmonics u x).w / (sixHarmonics u x).z)))
      ≤ stressSum (sixHarmonics u x)
        - β * testTrace u e x (stressTest x) / (linkEnergy u - 6) := hcore
  rw [hsum, hproj, hF₁] at hcore'
  clear hcore hadm hsum hF₀ hF₁ hproj hmean g1 g2
  generalize (∑' i : ℕ, (stressCore β (sixHarmonics u x)).tail
    (fun j => contractionCost u j / (linkEnergy u - 6)) (2 * i + 4)) = S₁ at *
  generalize (∑' i : ℕ, (stressCore β (sixHarmonics u x)).A (2 * i + 2)
    * (sixHarmonics u x).N (2 * i + 2)) = S₂ at *
  generalize β * testTrace u e x (stressTest x) / (linkEnergy u - 6) = tr at *
  generalize β * (5.25 * ((stressTest x).r - 1) * oddReserve u e (stressTest x)
    - diagSquare u e x (stressTest x)) / (linkEnergy u - 6) = g₁ at *
  generalize β * (0.08 * min (x 6) 0.16) * (5 * (stressTest x).ρ
      * (1 + (1 + (sixHarmonics u x).w) * (sixHarmonics u x).m)
    + 2 * (stressTest x).a * ((stressTest x).r - 1) * ((sixHarmonics u x).m
      - (1 - x 6) * ((sixHarmonics u x).w / (sixHarmonics u x).z))) = g₂ at *
  generalize (stressCore β (sixHarmonics u x)).meanCoeff - (stressCore β (sixHarmonics u x)).P.κ
    * (sixHarmonics u x).t * (sixHarmonics u x).R₀ - (stressCore β (sixHarmonics u x)).P.σ
    - (stressCore β (sixHarmonics u x)).P.β * (stressCore β (sixHarmonics u x)).P.cE = cm at *
  generalize ((stressCore β (sixHarmonics u x)).H - 0.10 - 0.13 * (x 0 - 1))
    * (sixHarmonics u x).rOdd = o at *
  linarith

/-- **The bounds (E.17)** of chapter II.5 (`main.tex` lines 1919–2288): for a stable link with (E.1)
and (E.13), `d < .1176`, `.16 < x_i < 1.84`, `Z₀ < .16` and `w < .0236`. -/
theorem spreadBounds_of_reducedBounds {k : ℕ} (hk : 7 ≤ k)
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsStableLink 6 k u)
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (h1 : (sixScalars u x).InitialBounds)
    (h13 : (sixScalars u x).ReducedBounds) : (sixScalars u x).SpreadBounds := by
  obtain ⟨hs, ht, -⟩ := initial_scalars h1
  have hu' : IsSmoothLink 6 k u := hu.toIsSmoothLink
  obtain ⟨b1, b2, -, -, b5, -, -, -, -, b10, -, -, -, -, -, b16, b17, b18, -, -⟩ :=
    stress_scalar_bounds (D := sixHarmonics u x) h1 h13 (energy_gap hu')
  have hX : x 0 < 1.95 := h13.X_lt
  have hx : ∀ i, 0 ≤ x i := h1.x_nonneg
  have hsum : ∑ i, x i = 7 := h1.sum_x
  have hd0 : 0 ≤ spread x := b16
  have hd1 : spread x < 0.20 := b17
  obtain ⟨hδ0, hδ1, -⟩ := stress_axis hx hF.antitone hX rfl
  obtain ⟨d1, d2⟩ := stress_delta hsum (δ := min (x 6) 0.16) rfl
  have hm : (sixHarmonics u x).m = spread x / (sixHarmonics u x).z := rfl
  -- the first weight excludes `d ≥ .1176`
  have hd : spread x < 0.1176 := by
    by_contra hcon
    have h := stress_comparison hk hu hF h1 h13 (Or.inl ⟨rfl, rfl⟩)
    rw [zero_mul, add_zero] at h
    exact stress_row_one b1 b2.le hδ0 hδ1 (d2 (not_lt.mp hcon)) (not_lt.mp hcon) hd1.le hm rfl h
  -- the second weight bounds `z` and the mean
  have h := stress_comparison hk hu hF h1 h13 (Or.inr ⟨rfl, rfl, hd⟩)
  rw [d1 hd] at h
  obtain ⟨-, r2, r3⟩ := stress_row_two b1 b2.le b5 hd0 hd hm rfl h
  have hxi : ∀ i, |x i - 1| < 0.84 := fun i => by
    have h2 := sq_sub_one_le_spread hsum i
    refine abs_lt_of_sq_lt_sq ?_ (by norm_num)
    linarith
  exact
    { spread_lt := hd
      lt_x := fun i => by
        change 0.16 < x i
        linarith [(abs_lt.mp (hxi i)).1]
      x_lt := fun i => by
        change x i < 1.84
        linarith [(abs_lt.mp (hxi i)).2]
      Z₀_lt := by
        change (sixHarmonics u x).Z₀ < 0.16
        rw [b18]; exact r2
      w_lt := by
        change (sixHarmonics u x).w < 0.0236
        exact b10.trans_lt r3 }

end HarmonicMap
