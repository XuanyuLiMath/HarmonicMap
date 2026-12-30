module

public import HarmonicMap.Defs.SelfMC
public import HarmonicMap.SixSphere.SelfAngularPoles

/-!
# The scalar tests use only the height interval

III.6B.3 and III.6C.2–3 of `main.tex`. This permits substituting the
polynomial representatives even for fields defined
on the whole real line.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Agreement on the interval suffices for both tests. -/
theorem self_mc_congr (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∀ X Y : ℝ → ℝ → ℝ → ℝ, (∀ B V t, 0 ≤ 1 - t ^ 2 → X B V t = Y B V t) →
      selfLZMean ν X = selfLZMean ν Y) ∧
    (∀ X Y : ℝ → ℝ → ℝ → ℝ, (∀ B V t, 0 ≤ 1 - t ^ 2 → X B V t = Y B V t) →
      selfLZMass ν X = selfLZMass ν Y) := by
  intro ν
  have hr : ∀ᵐ t ∂ν, 0 < 1 - t ^ 2 := (self_angular_poles a ha).1
  constructor
  · intro X Y h
    have he (B V : ℝ) : (∫ t, X B V t ∂ν) = ∫ t, Y B V t ∂ν :=
      integral_congr_ae (hr.mono fun t ht => h B V t ht.le)
    rw [selfLZMean, selfLZMean, he, he]
  · intro X Y h
    have he (B V : ℝ) : (∫ t, X B V t ^ 2 ∂ν) = ∫ t, Y B V t ^ 2 ∂ν :=
      integral_congr_ae (hr.mono fun t ht => congrArg (· ^ 2) (h B V t ht.le))
    rw [selfLZMass, selfLZMass, he, he]

end HarmonicMap
