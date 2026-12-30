module

public import HarmonicMap.SixSphere.SelfMomentPairFirst
public import HarmonicMap.SixSphere.SelfMomentPairRadial

/-!
# Angular support of the pairing with degree one

III.3E.5, `main.tex` lines 13423–13442. Reflection selects the
even strong rows and the odd weak row of the quadratic for the
pairing with the first harmonic in the singular frames.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Only the last quadratic row of odd reflection parity contributes on the weak target. -/
theorem self_moment_pair_linear {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    {T : 𝓛 →ₗᵢ[ℝ] 𝓛} (hT : Function.Involutive T)
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    (t d : Fin 6 → ℝ) (Q : Fin 7 → 𝓛) :
    let J := fun r => harmonicProj 6 1 (fun ξ => ⟪u ξ, f r⟫)
    selfMomentPair e 8 0 t d Q J =
      selfMomentPair e 8 0 t d (selfStrongTarget (selfRadialEven T Q)) J +
      selfMomentPair e 8 0 t d (selfWeakTarget (selfRadialOdd T Q)) J := by
  intro J
  obtain ⟨-, he, ho⟩ := self_moment_pair_first hu hA h₀ hm
  rw [self_moment_pair_radial e hT hm, show selfRadialEven T J = _ from he,
    show selfRadialOdd T J = _ from ho]
  simp only [J, selfMomentPair, Fin.sum_univ_castSucc (n := 6), selfStrongTarget,
    selfWeakTarget, Fin.castSucc_ne_last, ite_false, ite_true, map_zero,
    inner_zero_left, inner_zero_right]

end HarmonicMap
