module

public import HarmonicMap.SixSphere.SelfCenteredBand
import HarmonicMap.SixSphere.ExteriorSeries

/-!
# The quadratic weight on the even part

III.1.14, `main.tex` lines 7963–7981. Apply the low-degree band
estimate to each component, then sum over the target coordinates.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "μ" => sphereMeasure 𝔼
local notation "𝓛" => Lp ℝ 2 μ
local notation "𝕊" => sphere (0 : 𝔼) 1

private theorem centered_weighted_transport {E : Type*} (A : E → E → ℝ) (n : E → ℝ)
    {I J V V' : ℝ} {P Q : ℕ → E}
    (hI : I = J) (hV : V = V')
    (h0 : Q 0 = P 0) (h2 : Q 2 = P 2) (h4 : Q 4 = P 4)
    (h : J ≤ A (Q 0) (Q 0) + 2 * A (Q 0) (Q 2) + A (Q 2) (Q 2) + 2 * A (Q 2) (Q 4) +
      0.0492 * (V' - n (Q 0) - n (Q 2))) :
    I ≤ A (P 0) (P 0) + 2 * A (P 0) (P 2) + A (P 2) (P 2) + 2 * A (P 2) (P 4) +
      0.0492 * (V - n (P 0) - n (P 2)) := by
  rwa [hI, hV, ← h0, ← h2, ← h4]

private theorem centered_weighted_component (e : OrthonormalBasis (Fin 7) ℝ 𝔼)
    {W : Fin 7 → ℝ} (hw : ∀ i, W i ≤ 0.0492) (v : 𝓛) {g : 𝕊 → ℝ}
    (hg : g =ᵐ[μ] v) (P : ℕ → 𝓛) (hp : ∀ j, Even j →
        (sphericalHarmonic 6 j).starProjection v = P j) :
    let A := quadraticOp (fun i => sphereMul 6 (e i)) W
    let F := fun ξ : 𝔼 => ∑ i, W i * (⟪ξ, e i⟫ : ℝ) ^ 2
    (∫ ξ, F ξ * g ξ ^ 2 ∂μ) ≤
      ⟪A (P 0), P 0⟫ + 2 * ⟪A (P 0), P 2⟫ +
      ⟪A (P 2), P 2⟫ + 2 * ⟪A (P 2), P 4⟫ +
      0.0492 * ((∫ ξ, g ξ ^ 2 ∂μ) - ‖P 0‖ ^ 2 - ‖P 2‖ ^ 2) := by
  intro A F
  have hq : ⇑(A v) =ᵐ[μ] fun ξ => F ξ * g ξ := by
    filter_upwards [coeFn_quadraticOp e W v, hg] with ξ h₁ h₂
    rw [h₁, h₂]
  have hI : (∫ ξ, F ξ * g ξ ^ 2 ∂μ) = ⟪A v, v⟫ := by
    rw [inner_eq_integral_of_aeeq _ _ hq hg.symm]
    simp_rw [sq, mul_assoc]
  have hN : (∫ ξ, g ξ ^ 2 ∂μ) = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq_integral_of_aeeq _ _ hg.symm hg.symm]
    simp_rw [sq]
  exact centered_weighted_transport (E := 𝓛) (P := P)
    (Q := fun j => (sphericalHarmonic 6 j).starProjection v)
    (fun a b => ⟪A a, b⟫) (fun a => ‖a‖ ^ 2)
    hI hN (hp 0 Even.zero) (hp 2 even_two) (hp 4 (by decide)) (self_centered_band e hw v)

private theorem centered_weighted_integrals {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (F : 𝔼 → ℝ) (cF : Continuous fun ξ : 𝕊 => F ξ) :
    ((∫ ξ, F ξ * ‖evenPart u ξ‖ ^ 2 ∂μ) = ∑ α, ∫ ξ, F ξ * evenPart u ξ α ^ 2 ∂μ) ∧
    ((∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂μ) = ∑ α, ∫ ξ, evenPart u ξ α ^ 2 ∂μ) := by
  have c (α : Fin 7) : Continuous fun ξ : 𝕊 => evenPart u ξ α :=
    (EuclideanSpace.proj (𝕜 := ℝ) α).continuous.comp (continuous_evenPart_sphere hu)
  have hnorm (ξ : 𝕊) : ‖evenPart u ξ‖ ^ 2 = ∑ α, evenPart u ξ α ^ 2 :=
    EuclideanSpace.real_norm_sq_eq _
  have hwI (α : Fin 7) : Integrable (fun ξ : 𝕊 => F ξ * evenPart u ξ α ^ 2) μ :=
    integrable_sphere_of_continuous 6 _ (cF.mul ((c α).pow 2))
  have hgI (α : Fin 7) : Integrable (fun ξ : 𝕊 => evenPart u ξ α ^ 2) μ :=
    integrable_sphere_of_continuous 6 _ ((c α).pow 2)
  simp_rw [hnorm, Finset.mul_sum]
  rw [integral_finsetSum _ (fun α _ => hwI α), integral_finsetSum _ (fun α _ => hgI α)]
  exact ⟨rfl, rfl⟩

private theorem centered_weighted_sum {a b c d v w p q : Fin 7 → ℝ}
    {I V P Q : ℝ} (hi : I = ∑ i, w i) (hv : V = ∑ i, v i)
    (hp : P = ∑ i, p i) (hq : Q = ∑ i, q i)
    (h : ∀ i, w i ≤ a i + 2 * b i + c i + 2 * d i + 0.0492 * (v i - p i - q i)) :
    I ≤ (∑ i, a i) + 2 * (∑ i, b i) + (∑ i, c i) + 2 * (∑ i, d i) +
      0.0492 * (V - P - Q) := by
  rw [hi, hv, hp, hq]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
  exact hs

private theorem centered_weighted_axis {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {W : Fin 7 → ℝ} (hw : ∀ i, W i ≤ 0.0492) :
    let A := quadraticOp (fun i => sphereMul 6 (e i)) W
    let φ := fun j α => harmonicProj 6 j fun η => u η α
    let F := fun ξ : 𝔼 => ∑ i, W i * (⟪ξ, e i⟫ : ℝ) ^ 2
    ∀ α, (∫ ξ, F ξ * (evenPart u ξ α) ^ 2 ∂μ) ≤
        ⟪A (φ 0 α), φ 0 α⟫ + 2 * ⟪A (φ 0 α), φ 2 α⟫ +
        ⟪A (φ 2 α), φ 2 α⟫ + 2 * ⟪A (φ 2 α), φ 4 α⟫ +
        0.0492 * ((∫ ξ, (evenPart u ξ α) ^ 2 ∂μ) - ‖φ 0 α‖ ^ 2 - ‖φ 2 α‖ ^ 2) := by
  intro A φ F
  obtain ⟨G, hG, -⟩ := exists_evenPart_classes hu
  have hp (j : ℕ) (hj : Even j) (α : Fin 7) :
      (sphericalHarmonic 6 j).starProjection (G α) = φ j α := by
    rw [← harmonicProj_of_ae_eq (hG α)]
    have h := harmonicProj_evenPart (contDiffOn_homExt_coord hu α) j
    rw [ite_eq_left hj] at h
    exact h
  intro α
  exact centered_weighted_component e hw (G α) (hG α) (fun j => φ j α)
    (fun j hj => hp j hj α)

/-- Quadratic weight bound leaving only four explicit pairings. -/
theorem self_centered_weighted {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {W : Fin 7 → ℝ} (hw : ∀ i, W i ≤ 0.0492) :
    let A := quadraticOp (fun i => sphereMul 6 (e i)) W
    let φ := fun j α => harmonicProj 6 j fun η => u η α
    let F := fun ξ : 𝔼 => ∑ i, W i * (⟪ξ, e i⟫ : ℝ) ^ 2
    (∫ ξ, F ξ * ‖evenPart u ξ‖ ^ 2 ∂μ) ≤
      (∑ α, ⟪A (φ 0 α), φ 0 α⟫) + 2 * (∑ α, ⟪A (φ 0 α), φ 2 α⟫) +
      (∑ α, ⟪A (φ 2 α), φ 2 α⟫) + 2 * (∑ α, ⟪A (φ 2 α), φ 4 α⟫) +
      0.0492 * ((∫ ξ, ‖evenPart u ξ‖ ^ 2 ∂μ) - degreeMass u 0 - degreeMass u 2) := by
  intro A φ F
  have cF : Continuous fun ξ : 𝕊 => F ξ :=
    continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((continuous_subtype_val.inner continuous_const).pow 2)
  obtain ⟨hF, hc⟩ := centered_weighted_integrals hu F cF
  exact centered_weighted_sum (a := fun i => ⟪A (φ 0 i), φ 0 i⟫)
    (b := fun i => ⟪A (φ 0 i), φ 2 i⟫) (c := fun i => ⟪A (φ 2 i), φ 2 i⟫)
    (d := fun i => ⟪A (φ 2 i), φ 4 i⟫) hF hc (degreeMass_eq u 0) (degreeMass_eq u 2)
    (centered_weighted_axis hu e hw)

end HarmonicMap
