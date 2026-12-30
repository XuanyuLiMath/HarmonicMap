module

public import HarmonicMap.SixSphere.SelfG19Trace
public import HarmonicMap.SixSphere.SelfG19Zonal
public import HarmonicMap.SixSphere.SelfG19Diagonal
public import HarmonicMap.SixSphere.ExteriorDegree
public import HarmonicMap.SixSphere.EvenSums
import HarmonicMap.SixSphere.DegreeCoupling

/-!
# Trace-free compression with the zonal correction

III.1.27, `main.tex` lines 10303–10331. Apply the corrected
trace estimate to each component, retaining the last diagonal entry.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

private theorem corrected_component (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6))
    {x : Fin 7 → ℝ} {τ : ℝ}
    (h : ∀ C : Fin 7 → Fin 7 → 𝓛 6, (∀ i j, C i j = C j i) → (∑ i, C i i = 0) →
      τ * (∑ i, ∑ j, ‖C i j‖ ^ 2) -
        0.105 * (7 / 6 * ‖C (Fin.last 6) (Fin.last 6)‖ ^ 2) ≤ ∑ i, x i * ∑ j, ‖C i j‖ ^ 2)
    {φ : 𝓛 6} (hφ : φ ∈ sphericalHarmonic 6 2) :
    τ * ‖φ‖ ^ 2 - 0.105 * (63 / 2 * (7 / 6 *
      ‖dirStep 6 0 (e (Fin.last 6)) (dirStep 6 1 (e (Fin.last 6)) φ)‖ ^ 2)) ≤
      9 / 2 * ∑ i, x i * ‖dirStep 6 1 (e i) φ‖ ^ 2 := by
  let C := fun i j => dirStep 6 0 (e j) (dirStep 6 1 (e i) φ)
  have hc := h C (fun i j => dirStep_second_comm (e j) (e i) hφ) (sum_dirStep_second e hφ)
  have hrow (i : Fin 7) : 7 * ∑ j, ‖C i j‖ ^ 2 = ‖dirStep 6 1 (e i) φ‖ ^ 2 := by
    have hi := (sum_normSq_dirStep e 0 (dirStep_mem 1 (e i) φ)).1
    push_cast at hi
    unfold C
    linarith only [hi]
  have hsum : 7 * ∑ i, ∑ j, ‖C i j‖ ^ 2 = 2 / 9 * ‖φ‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => hrow i]
    have hi := (sum_normSq_dirStep e 1 hφ).1
    push_cast at hi
    linarith only [hi]
  have hw : 7 * ∑ i, x i * ∑ j, ‖C i j‖ ^ 2 = ∑ i, x i * ‖dirStep 6 1 (e i) φ‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm, hrow]
  unfold C at hc
  unfold C at hw hsum
  linarith only [hc, hw, congrArg (τ * ·) hsum]

/-- The angle inequality for (G19), before division by the first-harmonic mass. -/
theorem self_g_nineteen_theta {u : (𝔼 6) → 𝔼 6} (hu : IsSmoothLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (h₆ : 0.563 ≤ x 5) (hl : x (Fin.last 6) ≤ 0.10)
    (hv : spread x - (1 - x (Fin.last 6)) ^ 2 / 6 ≤ 0.059) :
    let b := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼 6), e (Fin.last 6)⟫ ^ 2 - 1 / 7) • u ξ
      ∂(sphereMeasure (𝔼 6)))
    (0.247 + 0.70 * x (Fin.last 6)) * degreeMass u 2 - 0.105 * (3 / 16 * ‖b‖ ^ 2) ≤
      (sixHarmonics u x).θ * degreeMass u 2 := by
  intro b
  obtain ⟨hx, -, hsum⟩ := frame_weights hF hs
  have hh := self_g_nineteen_trace (E := 𝓛 6) hF.antitone h₆ hl
    (fun c hc => self_g_nineteen_diagonal hsum (hx _) hl hv hc)
  have hθ : (sixHarmonics u x).θ * degreeMass u 2 = 9 / 2 * loweredTensor u 1 := by
    have hD := (degree_lowered u hs 1).1
    push_cast at hD
    linarith only [hD, (theta_mul u ht x).1]
  have hT : loweredTensor u 1 = ∑ i, x i * ∑ α, ‖dirStep 6 1 (e i) (componentClass 2 u α)‖ ^ 2 := by
    rw [loweredTensor, Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by
      rw [tensorStep_frame_expand 1 (componentClass 2 u) β α]]
    exact frame_sum_normSq (frame_hyp hF hs) (fun i α => dirStep 6 1 (e i) (componentClass 2 u α))
  have hb := self_g_nineteen_zonal hu e
  dsimp only at hb
  unfold b
  rw [hθ, hT, hb, degreeMass_eq_sum_normSq]
  conv_rhs =>
    arg 2
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  conv_lhs =>
    simp only [Finset.mul_sum]
  rw [← sum_sub_distrib, mul_sum]
  exact sum_le_sum fun α _ =>
    corrected_component e hh (φ := componentClass 2 u α) (harmonicProj_mem 6 2 _)

end HarmonicMap
