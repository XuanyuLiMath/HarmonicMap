module

public import P2.Work_bdeg2

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : 𝔼 6 → 𝔼 k}

/-- B4: the relations behind `v_* ≤ 1`. -/
theorem reducedScalar_relations' (hu : IsSmoothLink 6 k u) (x : Fin 7 → ℝ)
    (_hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) :
    (linkEnergy u - 6) * (sixHarmonics u x).R₀ = (linkEnergy u - 6) + 6 * ‖sphereAverage u‖ ^ 2 ∧
      (linkEnergy u - 6) * (sixHarmonics u x).U
        = (∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
          - ‖sphereAverage u‖ ^ 2 - degreeMass u 2 ∧
      (linkEnergy u - 6) * ((sixHarmonics u x).R₀ * (sixHarmonics u x).vStar)
        = 8 * degreeMass u 2 + 30 * ((∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
          - ‖sphereAverage u‖ ^ 2 - degreeMass u 2) ∧
      18 * degreeMass u 3 + 44 * ((∫ ξ, ‖oddPart u ξ - firstHarmonic u ξ‖ ^ 2
          ∂(sphereMeasure (𝔼 6))) - degreeMass u 3)
        ≤ (linkEnergy u - 6) * ((sixHarmonics u x).R₀ * (1 - (sixHarmonics u x).vStar)) ∧
      degreeMass u 3 ≤ (∫ ξ, ‖oddPart u ξ - firstHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6))) ∧
      0 ≤ (∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)))
        - ‖sphereAverage u‖ ^ 2 - degreeMass u 2 ∧
      0 < (sixHarmonics u x).R₀ := by
  set P := ∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) with hPdef
  set Z := ∫ ξ, ‖oddPart u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) with hZdef
  set Y := ∫ ξ, ‖oddPart u ξ - firstHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (𝔼 6)) with hYdef
  have htne : (linkEnergy u - 6) ≠ 0 := ne_of_gt (by linarith)
  obtain ⟨hsum1, hsumE, hn0, hn1, hnn⟩ := degreeMass_sums' hu
  obtain ⟨hev2, hod2⟩ := hasSum_even_odd_degreeMass hu
  have hYeq : Y = Z - firstHarmonicMass u := integral_normSq_oddPart_sub_firstHarmonic hu
  -- the degree-`j` ratio
  have hqeq : ∀ j, j ≠ 1 → (sixHarmonics u x).q j
      = degreeMass u j / (linkEnergy u - 6) := fun j hj => by
    change (if j = 1 then (0 : ℝ) else _) = _
    exact ite_eq_right hj
  -- R₀ in closed form
  have hR0 : (sixHarmonics u x).R₀ = 1 + 6 * (‖sphereAverage u‖ ^ 2 / (linkEnergy u - 6)) := rfl
  have hR0eq : (linkEnergy u - 6) * (sixHarmonics u x).R₀
      = (linkEnergy u - 6) + 6 * ‖sphereAverage u‖ ^ 2 := by rw [hR0]; field_simp
  have hR0pos : 0 < (sixHarmonics u x).R₀ := by
    rw [hR0]
    have : 0 ≤ ‖sphereAverage u‖ ^ 2 / (linkEnergy u - 6) :=
      div_nonneg (sq_nonneg _) (by linarith)
    linarith
  -- reindexing of the even series
  have hinj2 : Function.Injective (fun i : ℕ => 2 * i) := mul_right_injective₀ two_ne_zero
  have hevReidx : HasSum (fun i : ℕ => degreeMass u (2 * i)) P := by
    have h := (hinj2.hasSum_iff (f := fun j => if Even j then degreeMass u j else 0)
      (fun y hy => by
        have hodd : ¬ Even y := by rintro ⟨m, rfl⟩; exact hy ⟨m, two_mul m⟩
        simp [hodd])).mpr hev2
    have hfeq : ((fun j => if Even j then degreeMass u j else 0) ∘ fun i : ℕ => 2 * i)
        = fun i => degreeMass u (2 * i) := by
      funext i; simp only [Function.comp_apply]; rw [ite_eq_left ⟨i, two_mul i⟩]
    rwa [hfeq] at h
  have hevShift : HasSum (fun i : ℕ => degreeMass u (2 * i + 4))
      (P - ‖sphereAverage u‖ ^ 2 - degreeMass u 2) := by
    have h := (hasSum_nat_add_iff' 2).mpr hevReidx
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Nat.mul_zero, Nat.mul_one, hn0] at h
    rw [show P - ‖sphereAverage u‖ ^ 2 - degreeMass u 2
      = P - (‖sphereAverage u‖ ^ 2 + degreeMass u 2) from by ring]
    exact h
  -- U
  have hqS : ∀ i, (sixHarmonics u x).q (2 * i + 4)
      = degreeMass u (2 * i + 4) / (linkEnergy u - 6) := fun i => hqeq (2 * i + 4) (by omega)
  have hUhasSum : HasSum (fun i => (sixHarmonics u x).q (2 * i + 4))
      ((P - ‖sphereAverage u‖ ^ 2 - degreeMass u 2) / (linkEnergy u - 6)) := by
    simp only [hqS]
    exact hevShift.div_const (linkEnergy u - 6)
  have hU : (sixHarmonics u x).U
      = (P - ‖sphereAverage u‖ ^ 2 - degreeMass u 2) / (linkEnergy u - 6) := hUhasSum.tsum_eq
  have hUeq : (linkEnergy u - 6) * (sixHarmonics u x).U
      = P - ‖sphereAverage u‖ ^ 2 - degreeMass u 2 := by rw [hU]; field_simp
  have hPnn : 0 ≤ P - ‖sphereAverage u‖ ^ 2 - degreeMass u 2 :=
    hasSum_le (fun i => degreeMass_nonneg u (2 * i + 4)) hasSum_zero hevShift
  -- vStar
  have hvStar : (linkEnergy u - 6) * ((sixHarmonics u x).R₀ * (sixHarmonics u x).vStar)
      = 8 * degreeMass u 2 + 30 * (P - ‖sphereAverage u‖ ^ 2 - degreeMass u 2) := by
    have hRvS : (sixHarmonics u x).R₀ * (sixHarmonics u x).vStar
        = 8 * (sixHarmonics u x).q 2 + 30 * (sixHarmonics u x).U := by
      show (sixHarmonics u x).R₀ * ((8 * (sixHarmonics u x).q 2 + 30 * (sixHarmonics u x).U)
        / (sixHarmonics u x).R₀) = _
      field_simp
    rw [hRvS, mul_add, hqeq 2 (by norm_num)]
    rw [show (linkEnergy u - 6) * (8 * (degreeMass u 2 / (linkEnergy u - 6)))
        = 8 * degreeMass u 2 from by field_simp,
      show (linkEnergy u - 6) * (30 * (sixHarmonics u x).U)
        = 30 * ((linkEnergy u - 6) * (sixHarmonics u x).U) from by ring, hUeq]
  -- reindexing of the odd series
  have hinj2' : Function.Injective (fun i : ℕ => 2 * i + 1) := fun a b h => by
    dsimp only at h; omega
  have hodReidx : HasSum (fun i : ℕ => degreeMass u (2 * i + 1)) Z := by
    have h := (hinj2'.hasSum_iff (f := fun j => if Even j then 0 else degreeMass u j)
      (fun y hy => by
        have hev : Even y := by
          rcases Nat.even_or_odd y with he | ho
          · exact he
          · obtain ⟨c, rfl⟩ := ho; exact absurd ⟨c, rfl⟩ hy
        simp [hev])).mpr hod2
    have hfeq : ((fun j => if Even j then 0 else degreeMass u j) ∘ fun i : ℕ => 2 * i + 1)
        = fun i => degreeMass u (2 * i + 1) := by
      funext i
      simp only [Function.comp_apply]
      rw [ite_eq_right (Nat.not_even_iff_odd.mpr ⟨i, rfl⟩)]
    rwa [hfeq] at h
  have hodShift : HasSum (fun i : ℕ => degreeMass u (2 * i + 3)) (Z - degreeMass u 1) := by
    have h := (hasSum_nat_add_iff' 1).mpr hodReidx
    simp only [Finset.sum_range_one, Nat.mul_zero, zero_add] at h
    exact h
  have hYZ : Z - degreeMass u 1 = Y := by rw [hn1]; exact hYeq.symm
  have hn3Y : degreeMass u 3 ≤ Y := by
    rw [← hYZ]
    simpa using le_hasSum hodShift 0 (fun j _ => degreeMass_nonneg u (2 * j + 3))
  -- the pointwise degree inequality
  have hle : ∀ j : ℕ,
      8 * (if j = 2 then degreeMass u 2 else 0)
      + 30 * ((if Even j then degreeMass u j else 0) - (if j = 0 then degreeMass u 0 else 0)
          - (if j = 2 then degreeMass u 2 else 0))
      + 18 * (if j = 3 then degreeMass u 3 else 0)
      + 44 * ((if Even j then 0 else degreeMass u j) - (if j = 1 then degreeMass u 1 else 0)
          - (if j = 3 then degreeMass u 3 else 0))
      ≤ sphericalEigenvalue 6 j * degreeMass u j - 6 * degreeMass u j
        + 6 * (if j = 0 then degreeMass u 0 else 0) := by
    intro j
    have hnn' := degreeMass_nonneg u j
    rcases j with _ | _ | _ | _ | n
    · simp only [Nat.even_iff]; norm_num [sphericalEigenvalue]
    · simp only [Nat.even_iff]; norm_num [sphericalEigenvalue]
    · simp only [Nat.even_iff]; norm_num [sphericalEigenvalue]; nlinarith [hnn']
    · simp only [Nat.even_iff]; norm_num [sphericalEigenvalue]; nlinarith [hnn']
    · have e0 : ((n + 4 : ℕ) ≠ 0) := by omega
      have e1 : ((n + 4 : ℕ) ≠ 1) := by omega
      have e2 : ((n + 4 : ℕ) ≠ 2) := by omega
      have e3 : ((n + 4 : ℕ) ≠ 3) := by omega
      have hlam36 : (36 : ℝ) ≤ sphericalEigenvalue 6 (n + 4) := by
        simp only [sphericalEigenvalue]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      simp only [e0, e1, e2, e3, ite_false, mul_zero, add_zero, sub_zero, zero_add]
      split_ifs with hev
      · nlinarith [hnn', hlam36]
      · have hn0ne : n ≠ 0 := by rintro rfl; exact hev (by decide)
        have hlam50 : (50 : ℝ) ≤ sphericalEigenvalue 6 (n + 4) := by
          have hn1' : (1 : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0ne
          simp only [sphericalEigenvalue]; push_cast; nlinarith [hn1']
        nlinarith [hnn', hlam50]
  have hRsum : HasSum (fun j => sphericalEigenvalue 6 j * degreeMass u j - 6 * degreeMass u j
      + 6 * (if j = 0 then degreeMass u 0 else 0)) (linkEnergy u - 6 * 1 + 6 * degreeMass u 0) :=
    (hsumE.sub (hsum1.mul_left 6)).add ((hasSum_ite_eq 0 (degreeMass u 0)).mul_left 6)
  have hLsum : HasSum (fun j =>
      8 * (if j = 2 then degreeMass u 2 else 0)
      + 30 * ((if Even j then degreeMass u j else 0) - (if j = 0 then degreeMass u 0 else 0)
          - (if j = 2 then degreeMass u 2 else 0))
      + 18 * (if j = 3 then degreeMass u 3 else 0)
      + 44 * ((if Even j then 0 else degreeMass u j) - (if j = 1 then degreeMass u 1 else 0)
          - (if j = 3 then degreeMass u 3 else 0)))
      (8 * degreeMass u 2 + 30 * (P - degreeMass u 0 - degreeMass u 2)
        + 18 * degreeMass u 3 + 44 * (Z - degreeMass u 1 - degreeMass u 3)) :=
    ((((hasSum_ite_eq 2 (degreeMass u 2)).mul_left 8).add
        (((hev2.sub (hasSum_ite_eq 0 (degreeMass u 0))).sub
          (hasSum_ite_eq 2 (degreeMass u 2))).mul_left 30)).add
      ((hasSum_ite_eq 3 (degreeMass u 3)).mul_left 18)).add
      (((hod2.sub (hasSum_ite_eq 1 (degreeMass u 1))).sub
        (hasSum_ite_eq 3 (degreeMass u 3))).mul_left 44)
  have hbig := hasSum_le hle hLsum hRsum
  -- conjunct 4
  have hconj4 : 18 * degreeMass u 3 + 44 * (Y - degreeMass u 3)
      ≤ (linkEnergy u - 6) * ((sixHarmonics u x).R₀ * (1 - (sixHarmonics u x).vStar)) := by
    have hexp : (linkEnergy u - 6) * ((sixHarmonics u x).R₀ * (1 - (sixHarmonics u x).vStar))
        = (linkEnergy u - 6) * (sixHarmonics u x).R₀
          - (linkEnergy u - 6) * ((sixHarmonics u x).R₀ * (sixHarmonics u x).vStar) := by ring
    rw [hexp, hR0eq, hvStar, ← hYZ]
    linarith [hbig, hn0]
  exact ⟨hR0eq, hUeq, hvStar, hconj4, hn3Y, hPnn, hR0pos⟩

end HarmonicMap
