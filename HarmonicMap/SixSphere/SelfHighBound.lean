module

public import HarmonicMap.SixSphere.SelfHighSum
public import HarmonicMap.SixSphere.SelfEvenCoeffs
public import HarmonicMap.SixSphere.CoreEven

/-!
# Lower bound for the higher even degrees

III.1.7–8, `main.tex` lines 6090–6256. After paying the centered mean
cost, use individual (HC) bounds at four and six and a multiple of the
eigenvalue from degree eight onwards.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

private theorem high_sum_split {f g : ℕ → ℝ} {a b : ℝ}
    (hf : Summable f) (hg : Summable g) (ha : a ≤ f 0) (hb : b ≤ f 1)
    (h : ∀ i, g i ≤ f (i + 2)) :
    a + b + (∑' i, g i) ≤ ∑' i, f i := by
  rw [← hf.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
  exact add_le_add (add_le_add ha hb) (hg.tsum_le_tsum h ((summable_nat_add_iff 2).mpr hf))

/-- **III.1.8**, sum the diagonal lower bounds before absorbing the adjacent pairs. -/
theorem self_high_bound {k : ℕ} {u : (𝔼 6) → 𝔼 k} (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    {G J L γ : ℝ} (hG : 0 ≤ G) (hJ : 0 ≤ J) (hL : 0 ≤ L) (hγ : 0 ≤ γ)
    (hγ' : γ ≤ 0.08) (H b₄ h4 h6 τ : ℝ) :
    let D := sixHarmonics u x
    let Q := 0.44 + 2 * γ
    let Z := fun j => 0.4 * sphericalEigenvalue 6 j + 2.1
      - 13 / 44 * Q * (sphericalEigenvalue 6 j - 24) + 8 * G + J
      + L * (36.25 + 12.5 / nuDegree j)
    let HC := fun j => H * (sphericalEigenvalue 6 j - 24)
      + (0.3 + γ) * (sphericalEigenvalue 6 j - 6) + G * (8 - b₄ * spread x)
      + J + L * (36.25 + 100 / nuDegree j - 85 * x 0 / 8)
      - 2 * (j : ℝ) / (2 * (j : ℝ) + 7) * Z j
    let tail := fun j =>
      (H * (sphericalEigenvalue 6 j - 24) + (0.3 + γ) * (sphericalEigenvalue 6 j - 6)
       + 8 * G + J + L * (36.25 + 100 / nuDegree j)) * D.q j
        - Z j * D.M j - 5 * L * (contractionCost u j / D.t)
    h4 ≤ HC 4 → h6 ≤ HC 6 → (∀ j : ℕ, 8 ≤ j → τ * sphericalEigenvalue 6 j ≤ HC j) →
    h4 * D.q 4 + h6 * D.q 6 +
      (∑' i : ℕ, τ * sphericalEigenvalue 6 (2 * i + 8) * D.q (2 * i + 8)) ≤
      -G * b₄ * spread x * D.U + ∑' i : ℕ, tail (2 * i + 4) := by
  intro D Q Z HC tail h₄ h₆ h₈
  let f := fun i : ℕ => tail (2 * i + 4) - G * b₄ * spread x * D.q (2 * i + 4)
  have st : Summable fun i : ℕ => tail (2 * i + 4) :=
    self_high_summable hu hharm hF hs ht G H L J γ
  have su : Summable fun i : ℕ => D.q (2 * i + 4) :=
    (even_degree_identity (x := x) hu hs ht).2.2.1
  have sf : Summable f := st.sub (su.mul_left (G * b₄ * spread x))
  have he : -G * b₄ * spread x * D.U + (∑' i : ℕ, tail (2 * i + 4)) = ∑' i, f i := by
    unfold f
    rw [st.tsum_sub (su.mul_left (G * b₄ * spread x)), tsum_mul_left]
    change _ = _ - G * b₄ * spread x * D.U
    ring
  obtain ⟨hq, hΛ⟩ := summable_eigenvalue_mul_q (x := x) hu ht
  have hi : Function.Injective (fun i : ℕ => 2 * i + 8) := fun _ _ h => by simpa using h
  have sg : Summable fun i : ℕ => τ * sphericalEigenvalue 6 (2 * i + 8) * D.q (2 * i + 8) := by
    refine ((hΛ.comp_injective hi).mul_left τ).congr fun i => ?_
    exact (mul_assoc _ _ _).symm
  have hf (i : ℕ) : HC (2 * i + 4) * D.q (2 * i + 4) ≤ f i :=
    self_high_coeff hu hharm hF hs ht hG hJ hL hγ hγ' H b₄ i
  rw [he]
  refine high_sum_split sf sg ((mul_le_mul_of_nonneg_right h₄ (hq 4)).trans (hf 0))
    ((mul_le_mul_of_nonneg_right h₆ (hq 6)).trans (hf 1)) fun i => ?_
  have h := hf (i + 2)
  rw [show 2 * (i + 2) + 4 = 2 * i + 8 by omega] at h
  exact (mul_le_mul_of_nonneg_right (h₈ _ (by omega)) (hq _)).trans h

end HarmonicMap
