module

public import HarmonicMap.SixSphere.SelfRotationSpectral
public import HarmonicMap.SixSphere.SelfRotationEigen
public import HarmonicMap.SixSphere.SelfRotationPolynomial
import HarmonicMap.SixSphere.SelfMomentElevenAxial

/-!
# A transverse slice of the twice-lowered array

III.1.18, `main.tex` lines 8707–8738. The sum of the transverse squares is
a quadratic form in the positive self-adjoint operator obtained by lowering
and then raising along the chosen axis.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

private theorem rotation_restrict {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H : Submodule ℝ E) [FiniteDimensional ℝ H] (D U : E →L[ℝ] E) (c A B : ℝ)
    (hU : ∀ x, U x ∈ H) (hp : ∀ x y, y ∈ H → ⟪U (D x), y⟫ = ⟪D x, D y⟫)
    (he : ∀ x ∈ H, ∀ r : ℝ, x ≠ 0 → c • U (D x) = r • x → r * (A - r) ≤ B)
    {φ : E} (hφ : φ ∈ H) :
    A * (c * ‖D φ‖ ^ 2) - c ^ 2 * ‖U (D φ)‖ ^ 2 ≤ B * ‖φ‖ ^ 2 := by
  let T : H →ₗ[ℝ] H :=
    (c • (U.comp D).toLinearMap).restrict fun x _ => H.smul_mem c (hU (D x))
  have hpair (x y : H) : ⟪T x, y⟫ = c * ⟪D x, D y⟫ := by
    change ⟪c • U (D x), (y : E)⟫ = _
    rw [real_inner_smul_left, hp x y y.property]
  have hT : T.IsSymmetric := fun x y => by
    rw [real_inner_comm (T y) x, hpair, hpair, real_inner_comm]
  have h (x : H) (r : ℝ) (hx : x ≠ 0) (hr : T x = r • x) : r * (A - r) ≤ B :=
    he x x.property r (fun hz => hx (Subtype.ext hz)) (congrArg (fun y : H => (y : E)) hr)
  have hb := self_rotation_spectral hT h (⟨φ, hφ⟩ : H)
  rw [hpair, real_inner_self_eq_norm_sq] at hb
  change A * (c * ‖D φ‖ ^ 2) - ‖c • U (D φ)‖ ^ 2 ≤ B * ‖φ‖ ^ 2 at hb
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at hb
  exact hb

private theorem rotation_scaled {j : ℕ} (hj : 3 ≤ j) {a : 𝔼} (ha : ‖a‖ = 1)
    {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 (j + 2)) :
    let K := (j : ℝ) + 2
    let c := (2 * (j : ℝ) + 9) * (2 * (j : ℝ) + 7)
    let w := dirStep 6 (j + 1) a φ
    let u := dirStep 6 (j + 2) a w
    (2 * K ^ 2 + K + 2) * (c * ‖w‖ ^ 2) - c ^ 2 * ‖u‖ ^ 2 ≤
      18 / 65 * K * (K - 1) * (2 * K + 3) * (2 * K + 1) * ‖φ‖ ^ 2 := by
  intro K c w u
  refine rotation_restrict (sphericalHarmonic 6 (j + 2)) (dirStep 6 (j + 1) a)
    (dirStep 6 (j + 2) a) c _ _ (dirStep_mem _ _) (fun x y hy =>
      self_moment_eleven_adjoint a (dirStep_mem _ _ _) hy) ?_ hφ
  intro x hx r hx' he
  obtain ⟨m, hm, hr⟩ := self_rotation_eigen (l := j + 1) ha hx hx' (r := r)
    (by unfold c at he; push_cast; ring_nf at he ⊢; exact he)
  have hp := self_rotation_polynomial (k := j + 2) (m := m) (by omega) hm
  dsimp only at hp
  unfold K
  rw [hr]
  push_cast at hp ⊢
  convert hp using 1
  ring

private theorem rotation_scale {j s d e u n : ℝ} (hj : 0 ≤ j)
    (hs : (2 * j + 7) * (s + e) = (j + 1) * d)
    (hu : (2 * j + 9) * u = d + (2 * j + 5) * e)
    (h : let K := j + 2
      let c := (2 * j + 9) * (2 * j + 7)
      (2 * K ^ 2 + K + 2) * (c * d) - c ^ 2 * u ≤
        18 / 65 * K * (K - 1) * (2 * K + 3) * (2 * K + 1) * n) :
    s ≤ 18 / 65 * ((j + 2) * (j + 1) / ((2 * j + 9) * (2 * j + 7))) * n := by
  rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < (2 * j + 7) * (2 * j + 5) by positivity)
  dsimp only at h
  linear_combination h + ((2 * j + 9) * (2 * j + 7)) * ((2 * j + 5) * hs + (2 * j + 7) * hu)

/-- The off-diagonal slice with one prescribed index costs at most 18/65
of the full squared norm of the two downward steps. -/
theorem self_rotation_slice {j : ℕ} (hj : 3 ≤ j) (b : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (h : Fin 7) {φ : 𝓛} (hφ : φ ∈ sphericalHarmonic 6 (j + 2)) :
    ∑ i ∈ Finset.univ.erase h, ‖dirStep 6 j (b i) (dirStep 6 (j + 1) (b h) φ)‖ ^ 2 ≤
      18 / 65 * (((j : ℝ) + 2) * (j + 1) / ((2 * j + 9) * (2 * j + 7))) * ‖φ‖ ^ 2 := by
  let w := dirStep 6 (j + 1) (b h) φ
  have hw : w ∈ sphericalHarmonic 6 (j + 1) := dirStep_mem _ _ _
  have hs := (sum_normSq_dirStep b j hw).1
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ h)] at hs
  have hu := (sphereMul_eq_dirStep_add (b h) hw).2
  simp only [b.norm_eq_one, one_pow, one_mul] at hu
  push_cast at hs hu
  refine rotation_scale (Nat.cast_nonneg j) (d := ‖w‖ ^ 2) (e := ‖dirStep 6 j (b h) w‖ ^ 2)
    (u := ‖dirStep 6 (j + 2) (b h) w‖ ^ 2) ?_ ?_ (rotation_scaled hj (b.norm_eq_one h) hφ)
  · linarith only [hs]
  · linarith only [hu]

end HarmonicMap
