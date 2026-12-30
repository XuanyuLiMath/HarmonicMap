module

public import HarmonicMap.SixSphere.SelfEvenSum

/-!
# The odd rotation series in (NE2)

III.1.18, `main.tex` lines 8740–8756. The lower degrees in Cauchy's
inequality use the odd mass and a small multiple of its weighted excess.
The upper degrees give exactly the excess, since its cubic term vanishes.
-/

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem rotation_odd_cauchy {f a b : ℕ → ℝ} (ha : Summable a) (hb : Summable b)
    (ha₀ : ∀ i, 0 ≤ a i) (hb₀ : ∀ i, 0 ≤ b i) (h : ∀ i, f i ^ 2 ≤ a i * b i) :
    (∑' i, f i) ^ 2 ≤ (∑' i, a i) * ∑' i, b i := by
  have hf : Summable f := by
    refine Summable.of_norm_bounded (ha.add hb) fun i => ?_
    rw [Real.norm_eq_abs]
    refine le_of_sq_le_sq ?_ (add_nonneg (ha₀ i) (hb₀ i))
    rw [sq_abs]
    linarith only [h i, sq_nonneg (a i + b i), sq_nonneg (a i - b i)]
  refine le_of_tendsto_of_tendsto' (hf.hasSum.tendsto_sum_nat.pow 2)
    (ha.hasSum.tendsto_sum_nat.mul hb.hasSum.tendsto_sum_nat) fun n => ?_
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range n)
    (fun i _ => ha₀ i) (fun i _ => hb₀ i) (fun i _ => h i)

private theorem rotation_odd_mass {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (ht : 6 < linkEnergy u) {x : Fin 7 → ℝ} :
    let D := sixHarmonics u x
    18 * (∑' i : ℕ, D.q (2 * i + 3)) ≤ D.R₀ - D.rOdd := by
  intro D
  let L := fun j => (sphericalEigenvalue 6 j - 6) * D.q j
  have hs : Summable fun i : ℕ => L (2 * i) :=
    (self_spectral_parseval (x := x) hu ht).2.summable.comp_injective
      (i := fun i : ℕ => 2 * i) (fun _ _ h => by simpa using h)
  have he : L 0 ≤ ∑' i : ℕ, L (2 * i) := by
    refine le_hasSum hs.hasSum 0 fun i hi => ?_
    have hi' : (1 : ℝ) ≤ ↑(2 * i) := by exact_mod_cast (show 1 ≤ 2 * i by omega)
    refine mul_nonneg ?_ ?_
    · unfold sphericalEigenvalue
      push_cast at hi' ⊢
      nlinarith only [hi']
    · simp only [D, sixHarmonics, ite_eq_right (show 2 * i ≠ 1 by omega)]
      exact div_nonneg ((degreeMass_sums hu).2.2.2.2 _) (sub_pos.mpr ht).le
  have hzero : L 0 = -6 * D.eStar := by
    change (sphericalEigenvalue 6 0 - 6) * (degreeMass u 0 / (linkEnergy u - 6)) =
      -6 * (‖sphereAverage u‖ ^ 2 / (linkEnergy u - 6))
    rw [(degreeMass_sums hu).2.2.1]
    norm_num [sphericalEigenvalue]
  rw [hzero] at he
  rw [self_odd_mass_eq (x := x) hu ht]
  change 1 - D.rOdd - (∑' i : ℕ, L (2 * i)) ≤ 1 + 6 * D.eStar - D.rOdd
  linarith only [he]

/-- Summing the adjacent odd-degree estimates gives the square-root bound (NE2). -/
theorem self_rotation_odd {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u) (ht : 6 < linkEnergy u)
    {x : Fin 7 → ℝ} {F : ℕ → ℝ}
    (h : ∀ j : ℕ, 3 ≤ j →
      let D := sixHarmonics u x
      F j ^ 2 ≤ 28 / 195 * (1 + (sphericalEigenvalue 6 j - 24) / 1800) * D.q j *
        (sphericalEigenvalue 6 (j + 2) - 24) * D.q (j + 2)) :
    let D := sixHarmonics u x
    (∑' i : ℕ, F (2 * i + 3)) ≤ Real.sqrt (14 / 1755 * D.rOdd * D.R₀) := by
  intro D
  obtain ⟨hq, hL⟩ := self_spectral_parseval (x := x) hu ht
  let R := fun j => (sphericalEigenvalue 6 j - 24) * D.q j
  have hr : Summable R :=
    (hL.summable.sub (hq.summable.mul_left 18)).congr fun j => by dsimp only [R, D]; ring
  have hq₀ (j : ℕ) (hj : 3 ≤ j) : 0 ≤ D.q j := by
    simp only [D, sixHarmonics, ite_eq_right (show j ≠ 1 by omega)]
    exact div_nonneg ((degreeMass_sums hu).2.2.2.2 _) (sub_pos.mpr ht).le
  have hr₀ (j : ℕ) (hj : 3 ≤ j) : 0 ≤ R j := by
    refine mul_nonneg ?_ (hq₀ j hj)
    have hj' : (3 : ℝ) ≤ j := by exact_mod_cast hj
    unfold sphericalEigenvalue
    push_cast
    nlinarith only [hj']
  have hinj (j : ℕ) : Function.Injective (fun i : ℕ => 2 * i + j) :=
    fun _ _ h' => by simpa using h'
  have hq3 : Summable fun i : ℕ => D.q (2 * i + 3) := hq.summable.comp_injective (hinj 3)
  have hr3 : Summable fun i : ℕ => R (2 * i + 3) := hr.comp_injective (hinj 3)
  have hr5 : Summable fun i : ℕ => R (2 * i + 5) := hr.comp_injective (hinj 5)
  have heq : (∑' i : ℕ, R (2 * i + 3)) = D.rOdd := by
    rw [← hr3.sum_add_tsum_nat_add 1, Finset.sum_range_one, mul_zero, zero_add,
      show R 3 = 0 by norm_num [R, sphericalEigenvalue], zero_add]
    change _ = ∑' i : ℕ, R (2 * i + 5)
    exact tsum_congr fun i => by rw [show 2 * (i + 1) + 3 = 2 * i + 5 by omega]
  have hb₀ (i : ℕ) : 0 ≤ R (2 * i + 5) := hr₀ _ (by omega)
  have hro : 0 ≤ D.rOdd := tsum_nonneg hb₀
  let a := fun i : ℕ => 28 / 195 * (D.q (2 * i + 3) + R (2 * i + 3) / 1800)
  have ha : Summable a := (hq3.add (hr3.div_const 1800)).mul_left _
  have ha₀ (i : ℕ) : 0 ≤ a i :=
    mul_nonneg (by norm_num) (add_nonneg (hq₀ _ (by omega))
      (div_nonneg (hr₀ _ (by omega)) (by norm_num)))
  have hprod (i : ℕ) : F (2 * i + 3) ^ 2 ≤ a i * R (2 * i + 5) := by
    refine (h _ (by omega : 3 ≤ 2 * i + 3)).trans_eq ?_
    dsimp only [a, R, D]
    rw [show 2 * i + 3 + 2 = 2 * i + 5 by omega]
    ring
  have hA : (∑' i, a i) ≤ 14 / 1755 * D.R₀ := by
    unfold a
    rw [tsum_mul_left, hq3.tsum_add (hr3.div_const 1800), tsum_div_const, heq]
    linarith only [rotation_odd_mass (x := x) hu ht, hro]
  apply Real.le_sqrt_of_sq_le
  refine (rotation_odd_cauchy ha hr5 ha₀ hb₀ hprod).trans ?_
  change (∑' i, a i) * D.rOdd ≤ _
  rw [mul_right_comm (14 / 1755 : ℝ)]
  exact mul_le_mul_of_nonneg_right hA hro

end HarmonicMap
