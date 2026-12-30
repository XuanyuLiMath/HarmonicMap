module

public import HarmonicMap.SixSphere.SelfRotationEstimates
public import HarmonicMap.SixSphere.SelfSpectral
import HarmonicMap.SixSphere.CoreEven
import HarmonicMap.SixSphere.SelfG15Adjacent
import HarmonicMap.SixSphere.SelfG15HighPair
import HarmonicMap.SixSphere.SelfG15Width
import HarmonicMap.SixSphere.SelfQuadraticMoment

/-!
# The high adjacent pairs in the localized comparison

III.1.23, `main.tex` lines 9667–9691. The two diagonal multipliers
and the rotation current have a common bound in terms of the geometric
mean of the adjacent masses. For degrees at least eight this also gives
absolute convergence by comparison with the energy series.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure (EuclideanSpace ℝ (Fin 7))

private theorem high_adjacent_abs {a d n m F q q' c l K : ℝ}
    (hd : 0 ≤ d) (hq : 0 ≤ q) (hq' : 0 ≤ q')
    (hn : |n| ≤ 0.4385 * Real.sqrt (q * q'))
    (hm : |m| ≤ 0.228 * Real.sqrt (q * q'))
    (hf : F ^ 2 ≤ c * q * l * q')
    (hK : |a| * 0.4385 + 0.228 * (9 / 22) * 0.30 * d + 0.893 * Real.sqrt (c * l) ≤ K) :
    |a * n + 9 / 22 * 0.30 * d * m - 0.893 * F| ≤ K * Real.sqrt (q * q') := by
  have hF : |F| ≤ Real.sqrt (c * l) * Real.sqrt (q * q') := by
    rw [← Real.sqrt_mul' _ (mul_nonneg hq hq'), ← Real.sqrt_sq_eq_abs F]
    exact Real.sqrt_le_sqrt (hf.trans_eq (by ring))
  have hp : 0 ≤ 9 / 22 * 0.30 * d := mul_nonneg (by norm_num) hd
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hp, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 0.893)]
  refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hn (abs_nonneg a))
    (mul_le_mul_of_nonneg_left hm hp)) (mul_le_mul_of_nonneg_left hF (by norm_num))).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg _))

private theorem high_adjacent_sum {q A : ℕ → ℝ} (hq : ∀ j, 0 ≤ q j)
    (he : Summable fun j => sphericalEigenvalue 6 j * q j)
    (hp : ∀ j, 8 ≤ j →
      |A j| ≤ 0.22 * sphericalEigenvalue 6 j * Real.sqrt (q j * q (j + 2))) :
    Summable A := by
  have he' : Summable fun j => sphericalEigenvalue 6 (j + 2) * q (j + 2) :=
    (summable_nat_add_iff 2).mpr he
  refine Summable.of_norm_bounded_eventually_nat ((he.add he').mul_left 0.22) ?_
  filter_upwards [Filter.eventually_ge_atTop 8] with j hj
  have hl : 0 ≤ sphericalEigenvalue 6 j ∧
      sphericalEigenvalue 6 j ≤ sphericalEigenvalue 6 (j + 2) := by
    unfold sphericalEigenvalue
    push_cast
    constructor <;> linarith only [Nat.cast_nonneg (α := ℝ) j, sq_nonneg (j : ℝ)]
  have hs : Real.sqrt (q j * q (j + 2)) ≤ q j + q (j + 2) := by
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg (hq _) (hq _), ?_⟩
    linarith only [sq_nonneg (q j - q (j + 2)), mul_nonneg (hq j) (hq (j + 2))]
  rw [Real.norm_eq_abs]
  refine (hp j hj).trans ((mul_le_mul_of_nonneg_left hs
    (mul_nonneg (by norm_num) hl.1)).trans ?_)
  rw [mul_assoc, mul_add]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hl.2 (hq _))) (by norm_num)

private theorem high_adjacent_original {u : 𝔼 → 𝔼}
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hX : x 0 ≤ 1.754)
    {j : ℕ} (hj : 2 ≤ j) :
    let D := sixHarmonics u x
    |D.N j| ≤ 0.4385 * Real.sqrt (D.q j * D.q (j + 2)) := by
  have ht' : 0 ≤ linkEnergy u - 6 := (sub_pos.mpr ht).le
  have hn := (self_pair_le hF hs j).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hX] : x 0 / 4 ≤ 0.4385) (Real.sqrt_nonneg _))
  dsimp only
  rw [(sixHarmonics_MN (show j ≠ 1 by omega)).2, sixHarmonics_q (show j ≠ 1 by omega),
    sixHarmonics_q (show j + 2 ≠ 1 by omega), abs_div, abs_of_nonneg ht',
    div_mul_div_comm, ← sq, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq ht',
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hn ht'

/-- The combined adjacent series in (J10) converges absolutely. The even
tail from degree four is paid from the diagonal reserve in (HC). -/
theorem self_g_fifteen_high_adjacent {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) (hd : spread x ≤ 0.226)
    (h₆ : 0.563 ≤ x 5) (hX : x 0 ≤ 1.754) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059)
    (f : OrthonormalBasis (Fin 7) ℝ 𝔼) {H : ℝ} (hH : 0.5166 ≤ H) :
    let y := (7 - x (Fin.last 6)) / 6
    let r := fun i => if i = Fin.last 6 then (0 : ℝ) else x i - y
    let ζ := fun ξ : 𝔼 => ∑ i, (-r i) * ⟪ξ, e i⟫ ^ 2
    let D := sixHarmonics u x
    let N := fun j => if j = 1 then (0 : ℝ) else
      (∫ ξ, ζ ξ * ⟪harmonicPart u j ξ, harmonicPart u (j + 2) ξ⟫ ∂μ) / D.t
    let w := fun i h => if i = Fin.last 6 ∨ h = Fin.last 6 then (0 : ℝ)
      else (x i - x h) * Real.sqrt (4 * x i * x h / (x i + x h) ^ 2)
    let B := ∑ i, ∑ h ∈ Ioi i, w i h ^ 2
    let b := fun i h => w i h / Real.sqrt B
    let P := fun (j : ℕ) i => harmonicProj 6 j (fun ξ => ⟪u ξ, f i⟫)
    let N' := fun j => Real.sqrt 63 * ∑ i, ∑ h, b i h *
      ⟪sphereMul 6 (e h) (sphereMul 6 (e i) (P j i)), P (j + 2) h⟫
    let F := fun j : ℕ => (4 * (j : ℝ) + 14) * |N' j| / (18 * D.t)
    let bᵥ := Real.sqrt ((spread x - (1 - x (Fin.last 6)) ^ 2 / 6) / 0.059)
    let A := fun j => (0.18 * (cDegree j - 22) - 21.182886) * D.N j +
      9 / 22 * 0.30 * (cDegree j - 22) * N j - 0.893 * bᵥ * F j
    Summable A ∧
      -(∑' i : ℕ, A (2 * i + 4)) ≤ (6.65 - 5.1) * D.q 4 + (42 * H + 3.9) * D.q 6 +
        ∑' i : ℕ, (0.546 * sphericalEigenvalue 6 (2 * i + 8) - 25 - 1.40) * D.q (2 * i + 8) := by
  intro y r ζ D N w B b P N' F bᵥ A
  obtain ⟨hq, he⟩ := summable_eigenvalue_mul_q (x := x) hu ht
  obtain ⟨-, -, -, -, -, hf⟩ := self_rotation_estimates hu hharm hF hs ht
    (hd.trans (by norm_num)) (le_trans (by norm_num) h₆) (hX.trans (by norm_num))
    (hl.trans (by norm_num)) (hv.trans (by norm_num)) f
  have hb : bᵥ ^ 2 ≤ 1 := by
    have hb₁ : bᵥ ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by
      rw [div_le_iff₀ (by norm_num)]
      linarith only [hv]⟩
    simpa only [one_pow] using pow_le_pow_left₀ (show 0 ≤ bᵥ from Real.sqrt_nonneg _) hb₁ 2
  have hp (j : ℕ) (hj : j = 4 ∨ j = 6 ∨ 8 ≤ j) :
      |A j| ≤ (if j < 8 then 10.8 else 0.22 * sphericalEigenvalue 6 j) *
        Real.sqrt (D.q j * D.q (j + 2)) := by
    have hc : 0 ≤ cDegree j - 22 := by
      have hj' : (4 : ℝ) ≤ j := by exact_mod_cast (show 4 ≤ j by omega)
      unfold cDegree
      linarith only [hj', sq_nonneg ((j : ℝ) - 4)]
    have hn : |N j| ≤ 0.228 * Real.sqrt (D.q j * D.q (j + 2)) := by
      unfold N
      rw [ite_eq_right (show j ≠ 1 by omega)]
      exact self_g_fifteen_width hu hF hs ht hl hv (by omega)
    unfold A
    rw [mul_assoc (0.893 : ℝ)]
    refine high_adjacent_abs hc (hq j) (hq (j + 2))
      (high_adjacent_original hF hs ht hX (j := j) (by omega)) hn ?_
      (self_g_fifteen_adjacent hj)
    rw [mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) hb).trans (hf j (by omega))
  have hA : Summable A := high_adjacent_sum hq he fun j hj => by
    simpa only [ite_eq_right (not_lt.mpr hj)] using hp j (.inr (.inr hj))
  exact ⟨hA, self_g_fifteen_high_pair hq (self_spectral_parseval (x := x) hu ht).1.summable
    he hA hp hH⟩

end HarmonicMap
