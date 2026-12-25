module

public import HarmonicMap.SixSphere.ComparisonCore
public import HarmonicMap.Defs.PlainCore
public import HarmonicMap.SixSphere.ThirdHarmonic
public import HarmonicMap.SixSphere.DegreeCoupling
public import HarmonicMap.SixSphere.LengthMoments

/-!
# II.3: the comparison (E.12) for a plain test

`main.tex` lines 1338–1675. The core inequality is applied with the tangent of the reciprocal at
`u₀`, without a diagonal correction. The degrees `j ≥ 4` are bounded with (E.Q) and with the bound
`17/8 X` for the contraction cost; the sign of (E.B1) and of the trace give the claim.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

namespace Comparison

variable (K : Comparison)

/-- The coefficients of (E.12) agree with those of the core inequality. -/
theorem toCore_coeffs : K.toCore.G = K.G ∧ K.toCore.H = K.H ∧ K.toCore.L₀ = K.L₀ ∧
    K.toCore.JStar = K.JStar ∧ K.toCore.Lc = K.Lc ∧ K.toCore.W = K.W ∧ K.toCore.DH = K.DH ∧
    K.toCore.Dm = K.Dm ∧ K.toCore.Af = K.Af ∧ K.toCore.D₀ = K.D₀ ∧ K.toCore.rφ = K.rφ ∧
    K.toCore.F₀ = K.F₀ ∧ K.toCore.F₁ = K.F₁ := by
  have hG : K.toCore.G = K.G := by
    simp only [Core.G, G, toCore]; ring
  have hL : K.toCore.L₀ = K.L₀ := rfl
  have hJ : K.toCore.JStar = K.JStar := rfl
  have hc : K.toCore.Lc = K.Lc := rfl
  have hW : K.toCore.W = K.W := by rw [Core.W, W, hG, hL]
  refine ⟨hG, ?_, hL, hJ, hc, hW, ?_, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · simp only [Core.H, H, BStar, toCore]
    rw [mul_comm (18 : ℝ) ((1 - K.P.u₀) ^ 2), ← div_div]
    ring
  · rw [Core.DH, DH, hL, hJ]
  · rw [Core.Dm, Dm, hL, hJ]
  · rw [Core.Af, Af, hL]; rfl
  · rw [Core.D₀, D₀, hG, hc]; simp only [toCore, mul_zero, sub_zero]
  · rw [Core.rφ, rφ, hG, hc, hW]; rfl

/-- The projection cost, the coefficient of the mean and the coefficients of degrees two and of the
pairs agree. -/
theorem toCore_costs : K.toCore.projectionCost = K.projectionCost ∧
    K.toCore.meanCoeff = K.meanCoeff ∧ K.toCore.Q₂ = K.Q₂ ∧ ∀ j, K.toCore.A j = K.A j := by
  obtain ⟨hG, hH, hL, hJ, -, -, hDH, hDm, -, hD₀, -, -, -⟩ := K.toCore_coeffs
  refine ⟨?_, ?_, ?_, fun j => ?_⟩
  · rw [Core.projectionCost, projectionCost, hDH, hD₀]; rfl
  · rw [Core.meanCoeff, meanCoeff, hG, hH, hL]; rfl
  · rw [Core.Q₂, Q₂, hG, hH, hL, hJ, hDm]; rfl
  · rw [Core.A, A, hG, hL, hJ]

end Comparison

/-- `Var((φ - r)²) ≥ 0`. -/
theorem lengthVariance_nonneg (x : Fin 7 → ℝ) (r : ℝ) : 0 ≤ lengthVariance x r := by
  have hc : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1 =>
      (firstLength x ξ - r) ^ 2 := by
    unfold firstLength
    fun_prop
  have h := sq_integral_le_of_sq_le (μ := sphereMeasure (EuclideanSpace ℝ (Fin 7)))
    (h := fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1 => (firstLength x ξ - r) ^ 2)
    (f := fun ξ => ((firstLength x ξ - r) ^ 2) ^ 2) (g := fun _ => 1)
    (integrable_sphere_of_continuous 6 _ hc) (integrable_sphere_of_continuous 6 _ (hc.pow 2))
    (integrable_const _) (fun _ => sq_nonneg _) (fun _ => zero_le_one) (fun _ => by rw [mul_one])
  rw [integral_const, probReal_univ, one_smul, mul_one] at h
  rw [lengthVariance]
  linarith

section Plain

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k} {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))}
  {x : Fin 7 → ℝ} {T : TestCoeffs}

/-- Without a diagonal correction `V_Z = 0`. -/
theorem corrMap_eq_zero (hp : T.p = 0) : corrMap u e T = 0 := by
  ext1 v
  simp [corrMap, hp, sourceDiag]

/-- Without a diagonal correction the quadratic part of the correction vanishes. -/
theorem diagSquare_eq_zero (hp : T.p = 0) : diagSquare u e x T = 0 := by
  have h1 : (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 7)) 1 =>
      currentPairing (d := 6) u (fun ζ => corrMap u e T ζ) (corrMap u e T) ξ) = fun _ => 0 := by
    funext ξ
    simp [currentPairing, corrMap_eq_zero hp]
  rw [diagSquare, h1]
  simp [TestCoeffs.correction, hp]

/-- `‖(a A + Z) ξ ∧ z_o‖² ≥ 0`. -/
theorem oddReserve_nonneg (u : (𝔼 6) → 𝔼 k)
    (e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))) (T : TestCoeffs) :
    0 ≤ oddReserve u e T := by
  refine integral_nonneg fun ξ => ?_
  have h := abs_real_inner_le_norm (rotMap u e T ξ) (oddPart u ξ)
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, mul_pow] at h2
  exact sub_nonneg.mpr h2

/-- The scalars of a link under (E.1). -/
theorem initial_scalars (h1 : (sixScalars u x).InitialBounds) :
    0 < firstHarmonicMass u ∧ 0 < linkEnergy u - 6 ∧ linkEnergy u - 6 < 4 / 3 := by
  have hs : 0.759 < firstHarmonicMass u := h1.s_gt
  have hsB : firstHarmonicMass u + ‖sphereAverage u‖ ^ 2 ≤ 1 := h1.s_add_B_le
  have hB : 0 ≤ ‖sphereAverage u‖ ^ 2 := sq_nonneg _
  have hr : (linkEnergy u - 6 + 6) / (1 - ‖sphereAverage u‖ ^ 2) - 6 < 4 / 3 := h1.r_lt
  have h2 : 0 < 1 - ‖sphereAverage u‖ ^ 2 := by linarith
  have h3 : (linkEnergy u - 6 + 6) / (1 - ‖sphereAverage u‖ ^ 2) < 22 / 3 := by linarith
  rw [div_lt_iff₀ h2] at h3
  exact ⟨by linarith, h1.t_pos, by linarith⟩

/-- `D_p > 0` for a plain test under (E.1). -/
theorem plain_Dp_pos (hT : T.IsPlain) (h1 : (sixScalars u x).InitialBounds) :
    0 < T.Dp (linkEnergy u - 6) := by
  obtain ⟨-, -, ht⟩ := initial_scalars h1
  rw [TestCoeffs.Dp, TestCoeffs.Dc]
  rcases hT.r_eq with h | h
  · rw [h]; linarith
  · rw [h]; linarith

/-- The constants of (E.12) are admissible in the core inequality. -/
theorem toCore_admissible (hT : T.IsPlain) (h1 : (sixScalars u x).InitialBounds)
    {P : ComparisonParams} (hP : (Comparison.mk T P (sixHarmonics u x)).Admissible)
    (hDf : IsLinearBound u T.r P.Df) :
    (Comparison.mk T P (sixHarmonics u x)).toCore.Admissible u e := by
  obtain ⟨hG, hH, hL, hJ, hc, hW, hDH, hDm, hAf, hD₀, hrφ, -, -⟩ :=
    (Comparison.mk T P (sixHarmonics u x)).toCore_coeffs
  obtain ⟨hs, ht, -⟩ := initial_scalars h1
  have hDp := plain_Dp_pos hT h1
  have hr : 6 ≤ T.r := by
    rcases hT.r_eq with h | h
    · exact h.ge
    · rw [h]; norm_num
  have hA' : 0 ≤ T.A' := by
    rw [TestCoeffs.A']
    exact div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by norm_num)
  have ha : 0 ≤ T.a := by
    by_contra hneg
    have h2 : 2.5 * (P.β * T.A') ≤ 18 * P.β * T.h₀ := hP.L₀_le
    have h3 : 0 ≤ T.h₀ := by
      have h4 : 0 ≤ P.β * T.h₀ := by linarith [mul_nonneg hP.β_pos.le hA']
      exact nonneg_of_mul_nonneg_right h4 hP.β_pos
    rw [TestCoeffs.h₀] at h3
    have h5 : T.a * T.b < 0 := mul_neg_of_neg_of_pos (not_le.mp hneg) (by linarith [hT.add_eq])
    have h6 : 0 ≤ (T.r - 1) * T.a ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hz : 0 < (sixHarmonics u x).z := div_pos ht hs
  have hrec : 0 < 1 + (sixHarmonics u x).w - T.τ * (sixHarmonics u x).z := by
    have h2 := T.reciprocal_eq (t := linkEnergy u - 6) hs (by linarith)
    have h3 : 0 < T.Dc := by rw [TestCoeffs.Dc]; linarith
    exact h2 ▸ div_pos hDp (mul_pos h3 hs)
  have hcorr : corrMap u e T = 0 := corrMap_eq_zero hT.p_eq
  have hcorr' : T.correction x = 0 := by simp [TestCoeffs.correction, hT.p_eq]
  refine
    { β_pos := hP.β_pos
      σ_pos := hP.σ_pos
      κ_pos := hP.κ_pos
      r_ge := show (2 : ℝ) ≤ T.r by linarith
      a_nonneg := ha
      c_nonneg := hT.c_pos.le
      add_eq := hT.add_eq
      G_pos := hG ▸ hP.G_pos
      L₀_le := hL ▸ hJ ▸ hP.L₀_le
      Dm'_nonneg := hP.Dm'_nonneg
      Dm'_le := hDm ▸ hP.Dm'_le
      DH_le := hDH ▸ hP.DH_le
      Dp_ne := hDp.ne'
      C_moment := hP.C_moment
      paid := ?_
      reciprocal := reciprocal_ge_tangent hP.u₀_lt hz hrec
      linear := hDf
      η_nonneg := le_rfl
      diag := fun i => ?_
      mix := zero_mul _
      cross := fun ξ _ y => ?_
      quad := ⟨(Comparison.mk T P (sixHarmonics u x)).Af, 0, hP.Af_pos, le_rfl, fun i => ?_,
        le_of_eq ?_, Or.inl ⟨hT.p_eq, le_rfl⟩⟩
      variance := ⟨P.Vφ, (lengthVariance_nonneg _ _).trans hP.variance_le, ?_, ?_⟩ }
  · rw [hG, hc]
    exact hP.D₀_nonneg
  · change x i * T.p i = 0 * (1 - x i)
    simp [hT.p_eq]
  · change 10.5 * T.a * (T.r - 1) * (⟪normalizedHarmonic u ξ, y⟫ * ⟪corrMap u e T ξ, y⟫
      - ⟪normalizedHarmonic u ξ, corrMap u e T ξ⟫ * ‖y‖ ^ 2)
        ≤ 0 * ⟪normalizedHarmonic u ξ, y⟫ ^ 2 + 0 * ‖y‖ ^ 2
    simp [hcorr]
  · rw [hAf]
    change _ ≤ _ + 24.5 * P.β * T.ℓ * T.r * T.p i
    simp [hT.p_eq]
  · change (1 + 0) * (P.β * T.ℓ * T.K₁ + P.Dm') ^ 2 / _ = _ - 26.25 * _ - P.Dm'
    rw [hL]
    change _ = (Comparison.mk T P (sixHarmonics u x)).DF - _ - _
    rw [Comparison.DF]
    ring
  · rw [hrφ]
    exact hP.variance_le
  · rw [hW]
    change ((Comparison.mk T P (sixHarmonics u x)).W * √P.Vφ
      + 2 * P.β * T.c * T.Yc * √(T.correction x / (7 * _))) ^ 2 ≤ 4 * P.σ * (Comparison.mk T P _).Vc
    have hV : 0 ≤ P.Vφ := (lengthVariance_nonneg _ _).trans hP.variance_le
    rw [hcorr', zero_div, Real.sqrt_zero, mul_zero, add_zero, mul_pow, Real.sq_sqrt hV,
      Comparison.Vc]
    refine le_of_eq ?_
    have := hP.σ_pos.ne'
    change _ = 4 * P.σ * (_ / (4 * P.σ))
    field_simp

/-- One term of degree `j ≥ 4` (`main.tex` lines 1588–1591): (E.Q), the bound `17/8 X` for the
contraction cost, and `.40 d G` for the variance. -/
theorem toCore_tail_ge {K : Comparison} (hG : 0 < K.G) (hJ : 0 ≤ K.JStar) (hL : 0 ≤ K.L₀)
    {cost : ℕ → ℝ} {j : ℕ} (hj : 4 ≤ j) (hM : K.D.M j ≤ 2 * (j : ℝ) / (2 * (j : ℝ) + 7) * K.D.q j)
    (hc : cost j ≤ 17 / 8 * K.D.x 0 * K.D.q j) :
    K.Q j * K.D.q j + 0.40 * spread K.D.x * K.G * K.D.q j ≤ K.toCore.tail cost j := by
  obtain ⟨eG, eH, eL, eJ, -⟩ := K.toCore_coeffs
  have hj' : (4 : ℝ) ≤ j := by exact_mod_cast hj
  have hW : 0 ≤ Comparison.Wj j := by
    rw [Comparison.Wj, nuDegree]; positivity
  have hco : 0 ≤ 0.4 * sphericalEigenvalue 6 j + 2.1 - 0.13 * (sphericalEigenvalue 6 j - 24)
      + 8 * K.G + K.JStar + K.L₀ * Comparison.Wj j := by
    have h1 : 0 ≤ sphericalEigenvalue 6 j := by
      rw [sphericalEigenvalue]; push_cast; nlinarith
    have h2 := mul_nonneg hL hW
    linarith
  have h3 := mul_le_mul_of_nonneg_left hM hco
  have h4 := mul_le_mul_of_nonneg_left hc hL
  rw [Core.tail, Comparison.Q, eG, eH, eL, eJ]
  change _ ≤ (_ : ℝ) * K.D.q j - _ * K.D.M j - _
  linarith

/-- The series of the terms `Q_j q_j` converges if that of `λ_j q_j` does. -/
theorem summable_tail_coeff (K : Comparison) (hq : ∀ i : ℕ, 0 ≤ K.D.q (2 * i + 4))
    (h : Summable fun i : ℕ => sphericalEigenvalue 6 (2 * i + 4) * K.D.q (2 * i + 4)) :
    Summable fun i : ℕ => K.Q (2 * i + 4) * K.D.q (2 * i + 4) := by
  have hl : ∀ i : ℕ, 36 ≤ sphericalEigenvalue 6 (2 * i + 4) := fun i => by
    rw [sphericalEigenvalue]
    push_cast
    nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  -- a factor in `[0, 1]` keeps the convergence
  have key : ∀ (c : ℕ → ℝ) (g : ℕ → ℝ), (∀ i, 0 ≤ c i) → (∀ i, c i ≤ 1) → (∀ i, 0 ≤ g i) →
      Summable g → Summable fun i => c i * g i := fun c g h0 h1 hg hs =>
    Summable.of_nonneg_of_le (fun i => mul_nonneg (h0 i) (hg i))
      (fun i => mul_le_of_le_one_left (hg i) (h1 i)) hs
  have hlq : ∀ i : ℕ, 0 ≤ sphericalEigenvalue 6 (2 * i + 4) * K.D.q (2 * i + 4) := fun i =>
    mul_nonneg (by linarith [hl i]) (hq i)
  have s1 : Summable fun i : ℕ => K.D.q (2 * i + 4) :=
    Summable.of_nonneg_of_le hq (fun i => by nlinarith [hl i, hq i]) h
  have hr0 : ∀ i : ℕ, 0 ≤ 2 * ((2 * i + 4 : ℕ) : ℝ) / (2 * ((2 * i + 4 : ℕ) : ℝ) + 7) :=
    fun i => by positivity
  have hr1 : ∀ i : ℕ, 2 * ((2 * i + 4 : ℕ) : ℝ) / (2 * ((2 * i + 4 : ℕ) : ℝ) + 7) ≤ 1 :=
    fun i => (div_le_one (by positivity)).mpr (by linarith)
  have hn : ∀ i : ℕ, 1 ≤ nuDegree (2 * i + 4) := fun i => by
    rw [nuDegree]
    push_cast
    nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hn0 : ∀ i : ℕ, 0 ≤ 1 / nuDegree (2 * i + 4) := fun i =>
    one_div_nonneg.mpr (zero_le_one.trans (hn i))
  have hn1 : ∀ i : ℕ, 1 / nuDegree (2 * i + 4) ≤ 1 := fun i =>
    (div_le_one (zero_lt_one.trans_le (hn i))).mpr (hn i)
  have s2 := key _ _ hn0 hn1 hq s1
  have s3 := key _ _ hr0 hr1 hlq h
  have s4 := key _ _ hr0 hr1 hq s1
  have s5 := key _ _ hr0 hr1 (fun i => mul_nonneg (hn0 i) (hq i)) s2
  refine ((((((h.mul_left (K.H + 0.3)).add (s1.mul_left (-24 * K.H - 1.8
    + K.G * (8 - 0.40 * spread K.D.x) + K.JStar + K.L₀ * (36.25 - 85 * K.D.x 0 / 8)))).add
    (s2.mul_left (100 * K.L₀))).add (s3.mul_left (-0.27))).add
    (s4.mul_left (-(5.22 + 8 * K.G + K.JStar + 36.25 * K.L₀)))).add
    (s5.mul_left (-(12.5 * K.L₀)))).congr fun i => ?_
  rw [Comparison.Q, Comparison.Wj]
  ring

/-- The right-hand sides of (E.12) and of the core inequality differ only in the degrees at least
four and in the variance of `(φ - 1)²`. -/
theorem toCore_sum (K : Comparison) (cost : ℕ → ℝ) :
    K.toCore.sum cost = K.sum + ((∑' i : ℕ, K.toCore.tail cost (2 * i + 4))
      - (∑' i : ℕ, K.Q (2 * i + 4) * K.D.q (2 * i + 4))
      - 21 * K.G * lengthVariance K.D.x 1 * K.D.U) := by
  obtain ⟨eG, eH, -, -, -, -, -, -, -, -, -, eF₀, eF₁⟩ := K.toCore_coeffs
  obtain ⟨eP, eM, eQ, eA⟩ := K.toCore_costs
  rw [Comparison.sum, Core.sum, eP, eM, eQ, eG, eH, eF₀, eF₁]
  generalize (∑' i : ℕ, K.toCore.tail cost (2 * i + 4)) = S₁
  generalize (∑' i : ℕ, K.Q (2 * i + 4) * K.D.q (2 * i + 4)) = S₂
  simp only [eA]
  simp only [Comparison.toCore]
  ring

set_option linter.unusedVariables false in
/-- **Chapter II.3, (E.12)**: the comparison for a plain test with a nonnegative trace. -/
theorem comparison_sum_nonpos {k : ℕ} (hk : 7 ≤ k)
    {u : EuclideanSpace ℝ (Fin 7) → EuclideanSpace ℝ (Fin (k + 1))} (hu : IsStableLink 6 k u)
    {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}
    (hF : IsSingularFrame u e x) (h1 : (sixScalars u x).InitialBounds) {T : TestCoeffs}
    (hT : T.IsPlain) (htr : 0 ≤ testTrace u e x T) {P : ComparisonParams}
    (hP : (Comparison.mk T P (sixHarmonics u x)).Admissible) (hDf : IsLinearBound u T.r P.Df) :
    (Comparison.mk T P (sixHarmonics u x)).sum ≤ 0 := by
  obtain ⟨hs, ht, -⟩ := initial_scalars h1
  have ht6 : 6 < linkEnergy u := by linarith
  have hu' := hu.toIsSmoothLink
  have hK := toCore_admissible (e := e) hT h1 hP hDf
  have hcore := core_comparison hu' hu.harmonic hF hs ht6 h1.spread_lt.le hK
  have hstress := third_harmonic_inequality hu' hu.harmonic hF hs ht6
  obtain ⟨-, hM, -⟩ := degree_coupling hu' hF hs ht6
  obtain ⟨-, -, -, -, -, -, -, hcost, -⟩ := exterior_product_estimates hu' hu.harmonic hF hs ht6
  obtain ⟨hsq, htail⟩ := summable_core_terms hu' hu.harmonic hF hs ht6
  obtain ⟨cost, hcost'⟩ : ∃ cost, cost = fun j => contractionCost u j / (linkEnergy u - 6) :=
    ⟨_, rfl⟩
  -- the terms that are dropped
  have hz : 0 < (sixHarmonics u x).z := div_pos ht hs
  have hm : 0 ≤ (sixHarmonics u x).m := div_nonneg (by rw [spread]; positivity) hz.le
  have hx0 : ∀ i, 0 ≤ x i := h1.x_nonneg
  have hpair : 0 ≤ pairAverage x fun a b => a * b / ((a + 2 * b) * (b + 2 * a)) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    have h2 := hx0 i
    have h3 := hx0 j
    have h4 : 0 ≤ spread x := by rw [spread]; positivity
    positivity
  have hstress' : stressSum (sixHarmonics u x) ≤ 0 := by
    have h2 : 0 ≤ 0.308 * (sixHarmonics u x).m * (3 - 2 * spreadGain x) ^ 2 / 3
        * pairAverage x fun a b => a * b / ((a + 2 * b) * (b + 2 * a)) := by positivity
    have h3 : stressSum (sixHarmonics u x) + 0.308 * (sixHarmonics u x).m
        * (3 - 2 * spreadGain x) ^ 2 / 3
        * pairAverage x (fun a b => a * b / ((a + 2 * b) * (b + 2 * a))) ≤ 0 := hstress
    linarith
  -- the degrees at least four
  have hL₀ : 0 ≤ (Comparison.mk T P (sixHarmonics u x)).L₀ := by
    refine mul_nonneg hP.β_pos.le ?_
    rw [TestCoeffs.A']
    refine div_nonneg (mul_nonneg ?_ (sq_nonneg _)) (by norm_num)
    rcases hT.r_eq with h | h <;> rw [h] <;> norm_num
  have hJ₀ : 0 ≤ (Comparison.mk T P (sixHarmonics u x)).JStar := by linarith [hP.L₀_le]
  have hterm : ∀ i : ℕ, (Comparison.mk T P (sixHarmonics u x)).Q (2 * i + 4)
        * (sixHarmonics u x).q (2 * i + 4)
      + 0.40 * spread x * (Comparison.mk T P (sixHarmonics u x)).G
        * (sixHarmonics u x).q (2 * i + 4)
      ≤ (Comparison.mk T P (sixHarmonics u x)).toCore.tail cost (2 * i + 4) := fun i => by
    refine toCore_tail_ge hP.G_pos hJ₀ hL₀ (by omega) (hM _ (by omega)) ?_
    have h2 := hcost i
    have h3 : (sixHarmonics u x).q (2 * i + 4) = degreeMass u (2 * i + 4) / (linkEnergy u - 6) := by
      change (if 2 * i + 4 = 1 then (0 : ℝ) else _) = _
      exact ite_eq_right (by omega)
    rw [hcost']
    change contractionCost u (2 * i + 4) / (linkEnergy u - 6) ≤ 17 / 8 * x 0 * _
    rw [h3, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h2 ht.le
  have hq0 : ∀ i : ℕ, 0 ≤ (sixHarmonics u x).q (2 * i + 4) := fun i => by
    have h3 : (sixHarmonics u x).q (2 * i + 4) = degreeMass u (2 * i + 4) / (linkEnergy u - 6) := by
      change (if 2 * i + 4 = 1 then (0 : ℝ) else _) = _
      exact ite_eq_right (by omega)
    rw [h3]
    exact div_nonneg (Finset.sum_nonneg fun α _ => harmonicComponentSq_nonneg 6 _ _) ht.le
  have sQ := summable_tail_coeff (Comparison.mk T P (sixHarmonics u x)) hq0 hsq
  have hl : ∀ i : ℕ, 1 ≤ sphericalEigenvalue 6 (2 * i + 4) := fun i => by
    rw [sphericalEigenvalue]
    push_cast
    nlinarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have sq : Summable fun i : ℕ => (sixHarmonics u x).q (2 * i + 4) :=
    Summable.of_nonneg_of_le hq0 (fun i => le_mul_of_one_le_left (hq0 i) (hl i)) hsq
  have st := htail (Comparison.mk T P (sixHarmonics u x)).toCore rfl
  rw [← hcost'] at st
  have hsum := Summable.tsum_le_tsum hterm (sQ.add (sq.mul_left _)) st
  rw [sQ.tsum_add (sq.mul_left _), tsum_mul_left] at hsum
  have hU : ∑' i : ℕ, (sixHarmonics u x).q (2 * i + 4) = (sixHarmonics u x).U := rfl
  rw [hU] at hsum
  have hU0 : 0 ≤ (sixHarmonics u x).U := tsum_nonneg hq0
  -- the variance
  have hvar : lengthVariance x 1 ≤ 0.018 * spread x :=
    (lengthVariance_le hx0 h1.sum_x (fun i => (hF.antitone (Fin.zero_le i)).trans h1.X_lt.le)
      h1.spread_lt.le).1 1 (by norm_num) le_rfl
  have hGU := mul_nonneg hP.G_pos.le hU0
  have hvar' := mul_le_mul_of_nonneg_right hvar hGU
  have hd0 : 0 ≤ spread x := by rw [spread]; positivity
  have hdGU := mul_nonneg hd0 hGU
  -- the trace
  have htr' : 0 ≤ P.β * testTrace u e x T / (linkEnergy u - 6) :=
    div_nonneg (mul_nonneg hP.β_pos.le htr) ht.le
  have hr1 : 0 ≤ T.r - 1 := by
    rcases hT.r_eq with h | h
    · rw [h]; norm_num
    · rw [h]; norm_num
  have hres : 0 ≤ P.β * (5.25 * (T.r - 1) * oddReserve u e T - diagSquare u e x T)
      / (linkEnergy u - 6) := by
    rw [diagSquare_eq_zero hT.p_eq, sub_zero]
    exact div_nonneg (mul_nonneg hP.β_pos.le
      (mul_nonneg (mul_nonneg (by norm_num) hr1) (oddReserve_nonneg u e T))) ht.le
  have hcore' : (Comparison.mk T P (sixHarmonics u x)).toCore.sum cost
      + P.β * (5.25 * (T.r - 1) * oddReserve u e T - diagSquare u e x T) / (linkEnergy u - 6)
      + P.β * 0 * (5 * T.ρ * (1 + (1 + (sixHarmonics u x).w) * (sixHarmonics u x).m)
          + 2 * T.a * (T.r - 1) * ((sixHarmonics u x).m
            - (1 - x 6) * ((sixHarmonics u x).w / (sixHarmonics u x).z)))
      ≤ stressSum (sixHarmonics u x) - P.β * testTrace u e x T / (linkEnergy u - 6) :=
    hcost' ▸ hcore
  rw [mul_zero, zero_mul, add_zero] at hcore'
  have hmain : (Comparison.mk T P (sixHarmonics u x)).sum
      ≤ (Comparison.mk T P (sixHarmonics u x)).toCore.sum cost := by
    rw [toCore_sum]
    change _ ≤ _ + (_ - _ - 21 * _ * lengthVariance x 1 * (sixHarmonics u x).U)
    linarith
  linarith

end Plain

end HarmonicMap
