module

public import HarmonicMap.SixSphere.ExteriorDegree
public import HarmonicMap.SixSphere.EvenSums

/-!
# Trace-free compression and quadratic mass

III.1.10, `main.tex` lines 6913–6941. Apply the trace-free estimate to the
two successive lowering steps of each component of degree two. Keeping
the mass factor includes the case when the quadratic term vanishes.
-/

open MeasureTheory

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))
local notation "𝓛 " n:max => Lp ℝ 2 (sphereMeasure (EuclideanSpace ℝ (Fin (n + 1))))

private theorem trace_component (e : OrthonormalBasis (Fin 7) ℝ (𝔼 6))
    {x : Fin 7 → ℝ} {τ : ℝ}
    (h : ∀ C : Fin 7 → Fin 7 → 𝓛 6, (∀ i j, C i j = C j i) → (∑ i, C i i = 0) →
      τ * (∑ i, ∑ j, ‖C i j‖ ^ 2) ≤ ∑ i, x i * ∑ j, ‖C i j‖ ^ 2)
    {φ : 𝓛 6} (hφ : φ ∈ sphericalHarmonic 6 2) :
    τ * ‖φ‖ ^ 2 ≤ 9 / 2 * ∑ i, x i * ‖dirStep 6 1 (e i) φ‖ ^ 2 := by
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
  linarith only [hc, hw, congrArg (τ * ·) hsum]

/-- A lower bound on the trace-free Rayleigh quotient gives the same bound
on the weighted quadratic mass in the singular frame. -/
theorem self_trace_mass {k : ℕ} {u : (𝔼 6) → 𝔼 k}
    {e : OrthonormalBasis (Fin 7) ℝ (𝔼 6)} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0 < firstHarmonicMass u) (ht : 6 < linkEnergy u) {τ : ℝ}
    (h : ∀ C : Fin 7 → Fin 7 → 𝓛 6, (∀ i j, C i j = C j i) → (∑ i, C i i = 0) →
      τ * (∑ i, ∑ j, ‖C i j‖ ^ 2) ≤ ∑ i, x i * ∑ j, ‖C i j‖ ^ 2) :
    τ * degreeMass u 2 ≤ (sixHarmonics u x).θ * degreeMass u 2 := by
  have hθ : (sixHarmonics u x).θ * degreeMass u 2 = 9 / 2 * loweredTensor u 1 := by
    have hD := (degree_lowered u hs 1).1
    push_cast at hD
    linarith only [hD, (theta_mul u ht x).1]
  have hT : loweredTensor u 1 = ∑ i, x i * ∑ α, ‖dirStep 6 1 (e i) (componentClass 2 u α)‖ ^ 2 := by
    rw [loweredTensor, Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by
      rw [tensorStep_frame_expand 1 (componentClass 2 u) β α]]
    exact frame_sum_normSq (frame_hyp hF hs) (fun i α => dirStep 6 1 (e i) (componentClass 2 u α))
  rw [hθ, hT, degreeMass_eq_sum_normSq, Finset.mul_sum]
  conv_rhs =>
    arg 2
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun α _ =>
    trace_component e h (φ := componentClass 2 u α) (harmonicProj_mem 6 2 _)

end HarmonicMap
