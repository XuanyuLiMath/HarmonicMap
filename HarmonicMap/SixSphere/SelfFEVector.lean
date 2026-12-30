module

public import HarmonicMap.SixSphere.SelfFEScalar
public import HarmonicMap.SixSphere.SelfFEIntegrals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The strong even estimate in vector form

III.5C.1–2 of `main.tex`. Sum the six scalar estimates in an orthonormal
target frame. The inner product retains the sign of the mixed term.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The full even form (FE2) on the six strong components. -/
theorem self_fe_vector (a : 𝔼) (ha : ‖a‖ = 1) {F D : ℝ → 𝔽} {m b : 𝔽}
    (hF : ∀ i, ContinuousOn (fun t => F t i) (Icc (-1) 1))
    (hD : ∀ i, ContinuousOn (fun t => D t i) (Icc (-1) 1))
    (he : ∀ i, ∀ t ∈ Icc (-1) 1, F (-t) i = F t i)
    (hd : ∀ i, ∀ t ∈ Ioo (-1) 1, HasDerivAt (fun z => F z i) (D t i / (1 - t ^ 2)) t)
    {c d : ℝ} (hc : 6.3536 ≤ c) (hp : 0.01 ≤ d) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let v := m + (0.2 : ℝ) • b
    let f := fun t => F t - (m + (21 / 8 * (t ^ 2 - 1 / 7)) • b)
    let g := fun t => D t - (21 / 4 * t * s t) • b
    let P := fun t => m + ((s t)⁻¹ - 5 / 4) • b
    (∀ i, (∫ t, F t i ∂ν) = m i) →
    (∀ i, 14 * (∫ t, (t ^ 2 - 1 / 7) * F t i ∂ν) = b i) →
    (selfFEValue d + 0.011) * ‖b‖ ^ 2 + 0.65 * ‖v‖ ^ 2 +
      (-0.26 + 45.53 / 7 - 7.1) * ⟪b, v⟫ ≤
      (∫ t, selfFEForm c t ‖D t‖ ‖F t‖ ∂ν) -
      (-90.7 * ‖m‖ ^ 2 + 7.1 * ⟪m, b⟫ - 3.36 * ‖b‖ ^ 2) +
      d * (∫ t, ‖g t‖ ^ 2 / s t ∂ν) - 36 * (∫ t, s t * ‖F t - P t‖ ^ 2 ∂ν) -
      (∫ t, (4.2 + 10 * s t) * ‖f t‖ ^ 2 ∂ν) := by
  intro ν s v f g P hm hb
  obtain ⟨h₁, h₂, h₃, h₄⟩ := self_fe_integrals a ha hF hD c hm hb
  rw [h₁, h₂, h₃, h₄]
  have h (i : Fin 6) :
      (selfFEValue d + 0.011) * b i ^ 2 + 0.65 * v i ^ 2 +
        (-0.26 + 45.53 / 7 - 7.1) * b i * v i ≤
      (∫ t, selfFEForm c t (D t i) (F t i) ∂ν) -
        (-90.7 * m i ^ 2 + 7.1 * m i * b i - 3.36 * b i ^ 2) +
        d * (∫ t, g t i ^ 2 / s t ∂ν) - 36 * (∫ t, s t * (F t i - P t i) ^ 2 ∂ν) -
        (∫ t, (4.2 + 10 * s t) * f t i ^ 2 ∂ν) := by
    have hi := self_fe_scalar a ha (hF i) (hD i) (he i) (hd i) hc hp
    dsimp only at hi
    rw [hm i, hb i] at hi
    simpa only [f, v, P, g, s, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      smul_eq_mul] using hi
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc,
    ← Finset.mul_sum] at hh
  simpa only [ν, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, RCLike.inner_apply',
    conj_trivial] using hh

end HarmonicMap
