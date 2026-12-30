module

public import HarmonicMap.SixSphere.SelfJThree
public import HarmonicMap.SixSphere.SelfTieAverage
public import HarmonicMap.SixSphere.SelfTieSingle
import HarmonicMap.SixSphere.AngularFrame

/-!
# The third comparison for corrections unequal on tied axes

III.1.15, `main.tex` lines 8039–8058. Average the trial on each level
set of the squared singular values. All linear terms are unchanged,
and every quadratic loss decreases. For a single active axis in a
repeated level set the decrease also pays for the change of coefficients.
-/

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem tie_three_single {x p v : Fin 7 → ℝ} {k : Fin 7}
    (hx : ∀ i, 0 ≤ x i) (hk : ∀ i, i ≠ k → p i = 0)
    (hh : ∀ f : ℝ → ℝ, 0 ≤ f (x k) →
      ∑ i, f (x i) * v i ^ 2 ≤ (∑ i, f (x i) * p i ^ 2) / 2) :
    let S := ∑ i, x i * p i
    let T := fun q : Fin 7 → ℝ => ∑ i, x i * q i ^ 2
    let W := fun (A : ℝ) (q : Fin 7 → ℝ) => ∑ i, (1.731 + A * x i) * (x i * q i ^ 2)
    0.575 * S ^ 2 - W 1.731 p ≤ 0.476 * S ^ 2 - W 1.631 v ∧
      1.435 * T v ≤ 1.13 * T p := by
  intro S T W
  have h0 := hx k
  have hs : S = x k * p k := by
    unfold S
    rw [Finset.sum_eq_single k]
    · intro i _ hi
      simp [hk i hi]
    · simp
  have ht : T p = x k * p k ^ 2 := by
    unfold T
    rw [Finset.sum_eq_single k]
    · intro i _ hi
      simp [hk i hi]
    · simp
  have hw (A : ℝ) : W A p = (1.731 + A * x k) * (x k * p k ^ 2) := by
    unfold W
    rw [Finset.sum_eq_single k]
    · intro i _ hi
      simp [hk i hi]
    · simp
  have ht' : T v ≤ T p / 2 := hh (fun y => y) h0
  have hw' : W 1.631 v ≤ W 1.631 p / 2 := by
    have h := hh (fun y => (1.731 + 1.631 * y) * y) (by positivity)
    simpa only [mul_assoc, W] using h
  have hp : 0 ≤ T p := (mul_nonneg h0 (sq_nonneg _)).trans ht.ge
  refine ⟨?_, by linarith only [ht', hp]⟩
  rw [hs, hw]
  rw [hw] at hw'
  linarith only [hw', mul_nonneg h0 (sq_nonneg (p k)), sq_nonneg (x k * p k)]

/-- Validity of both forms of (J3) with order required only at distinct
squared singular values. -/
theorem self_j_three_ties {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {x α : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hs : 0.932 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 0.50)
    (hd : spread x ≤ 0.30) (hz' : (sixHarmonics u x).z < 0.44)
    (he' : (sixHarmonics u x).eStar < 0.065)
    (hze : (sixHarmonics u x).z * (sixHarmonics u x).eStar < 0.010)
    (hw0 : (sixHarmonics u x).w < 0.0725) (hX : x 0 < 1.89)
    {p : Fin 7 → ℝ} (hmono : ∀ i j, x j < x i → p i ≤ p j)
    (hp : ∀ i, 0 ≤ p i) (hp' : ∀ i, p i ≤ 0.22) (hp0 : ∀ i, 1 < x i → p i = 0)
    (hS : ∑ i, x i * p i ≤ 0.05) (hT : ∑ i, x i * p i ^ 2 ≤ 0.007)
    {A B C : ℝ}
    (hcase : (A = 1.631 ∧ B = 1.435 ∧ C = 0.476) ∨ (A = 1.731 ∧ B = 1.13 ∧ C = 0.575 ∧
      ∃ i, ∀ j, j ≠ i → p j = 0)) :
    let z := (sixHarmonics u x).z
    let S := ∑ i, x i * p i
    let T := ∑ i, x i * p i ^ 2
    let Z := ∑ i, ((1 - x i) * (1.14 + 0.176 / (1 + x i)) * (x i * p i) -
      (1.731 + A * x i) * (x i * p i ^ 2))
    1.6 / (1 - 0.2407 * z) - 1.8782 - 0.008 * z +
      (0.0023 + 0.308 * spreadGain x + 0.073 * pairRatio x) * spread x / z -
      0.0375 * spread x + (C * S ^ 2 + Z) / z + (0.230 * S - B * T) ≤ 0 := by
  by_cases hbad : ∀ i j, x j ≤ x i → p i ≤ p j
  · exact self_j_three hu hF hA hs ht ht' hZ hd hz' he' hze hw0 hX hbad hp hp' hp0 hS hT hcase
  intro z S T Z
  have hs0 : 0 < firstHarmonicMass u := lt_trans (by norm_num) hs
  have hz0 : 0 < z := div_pos (sub_pos.mpr ht) hs0
  have hx := (frame_facts hF hs0).1
  let F := fun i => Finset.univ.filter fun j => x j = x i
  let v := fun i => (∑ j ∈ F i, p j) / ((F i).card : ℝ)
  obtain ⟨hv, hv₀, hv₁, hvz, hlin, hquad⟩ := self_tie_average hmono hp hp' hp0
  have hSv : ∑ i, x i * v i = S := hlin id
  have hTv : ∑ i, x i * v i ^ 2 ≤ T := hquad id hx
  have hg := self_j_three hu hF hA hs ht ht' hZ hd hz' he' hze hw0 hX
    (p := v) hv hv₀ hv₁ hvz (hSv.le.trans hS) (hTv.trans hT)
    (A := 1.631) (B := 1.435) (C := 0.476) (Or.inl ⟨rfl, rfl, rfl⟩)
  let W := fun (A : ℝ) (q : Fin 7 → ℝ) => ∑ i, (1.731 + A * x i) * (x i * q i ^ 2)
  have hcmp : C * S ^ 2 - W A p ≤ 0.476 * S ^ 2 - W 1.631 v ∧
      1.435 * (∑ i, x i * v i ^ 2) ≤ B * T := by
    rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, k, hk⟩
    · have hW : W 1.631 v ≤ W 1.631 p := by
        have h := hquad (fun y => (1.731 + 1.631 * y) * y) (by
          intro i
          have := hx i
          positivity)
        simpa only [W, mul_assoc] using h
      exact ⟨sub_le_sub_left hW _, mul_le_mul_of_nonneg_left hTv (by norm_num)⟩
    · have hj : ∃ j, j ≠ k ∧ x j = x k := by
        by_contra! h
        have hpv : ∀ i j, x j ≤ x i → p i ≤ p j := by
          intro i j hij
          rcases hij.eq_or_lt with he | he
          · by_cases hi : i = k
            · subst i
              rw [show j = k by by_contra h'; exact h j h' he]
            · rw [hk i hi]
              exact hp j
          · exact hmono i j he
        exact hbad hpv
      obtain ⟨j, hj, he⟩ := hj
      exact tie_three_single hx hk (self_tie_single hj he hk (hp k) hlin)
  let L := fun q : Fin 7 → ℝ => ∑ i, (1 - x i) * (1.14 + 0.176 / (1 + x i)) * (x i * q i)
  have hl : L v = L p := by
    have h := hlin (fun y => (1 - y) * (1.14 + 0.176 / (1 + y)) * y)
    simpa only [L, mul_assoc] using h
  unfold L at hl
  dsimp only at hg
  rw [Finset.sum_sub_distrib, hSv, hl] at hg
  unfold Z
  rw [Finset.sum_sub_distrib]
  have hc : (C * S ^ 2 + (L p - W A p)) / z ≤
      (0.476 * S ^ 2 + (L p - W 1.631 v)) / z :=
    div_le_div_of_nonneg_right (by linarith only [hcmp.1]) hz0.le
  unfold W L at hc
  have h₂ := hcmp.2
  unfold z at hc ⊢
  unfold T at h₂ ⊢
  linarith only [hc, hg, h₂]

end HarmonicMap
