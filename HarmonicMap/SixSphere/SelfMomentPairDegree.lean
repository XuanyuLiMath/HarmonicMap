module

public import HarmonicMap.Defs.SelfOdd
import HarmonicMap.SixSphere.SelfEvenMeanSplit
import HarmonicMap.SixSphere.SelfFlipDegree
import HarmonicMap.SixSphere.SelfG18Parity

/-!
# Splitting a degree between the strong parities and the weak row

III.3E.5–6, `main.tex` lines 13411–13450. The two strong target
pieces retain their round degree. The last target row contributes
its full mass independently of the source reflection.
-/

open MeasureTheory

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Separate the weak target coordinate from the strong mass. -/
theorem self_moment_pair_mass (V : Fin 7 → 𝓛) :
    selfOddMass V = selfOddMass (selfStrongTarget V) + ‖V (Fin.last 6)‖ ^ 2 := by
  simp only [selfOddMass, Fin.sum_univ_castSucc (n := 6), selfStrongTarget,
    Fin.castSucc_ne_last, ite_false, ite_true, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero]

/-- Both strong reflection components stay in the given degree and split its strong mass. -/
theorem self_moment_pair_degree (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T) (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    {j : ℕ} {V : Fin 7 → 𝓛} (hv : ∀ r, V r ∈ sphericalHarmonic 6 j) :
    let E := selfStrongTarget (selfRadialEven T V)
    let O := selfStrongTarget (selfRadialOdd T V)
    (∀ r, E r ∈ sphericalHarmonic 6 j) ∧ (∀ r, O r ∈ sphericalHarmonic 6 j) ∧
      selfOddMass V = selfOddMass E + selfOddMass O + ‖V (Fin.last 6)‖ ^ 2 := by
  intro E O
  have ht (r) := (self_flip_degree e hT h₀ hm j).1 _ (hv r)
  have he (r) : selfRadialEven T V r ∈ sphericalHarmonic 6 j :=
    Submodule.smul_mem _ _ (Submodule.add_mem _ (hv r) (ht r))
  have ho (r) : selfRadialOdd T V r ∈ sphericalHarmonic 6 j :=
    Submodule.smul_mem _ _ (Submodule.sub_mem _ (hv r) (ht r))
  refine ⟨(self_even_target_mem j _ he).1, (self_even_target_mem j _ ho).1, ?_⟩
  have hE : E = selfRadialEven T (selfStrongTarget V) := by
    funext r
    by_cases hr : r = Fin.last 6
    · simp only [E, selfStrongTarget, selfRadialEven, ite_eq_left hr, map_zero, add_zero, smul_zero]
    · simp only [E, selfStrongTarget, selfRadialEven, ite_eq_right hr]
  have hO : O = selfRadialOdd T (selfStrongTarget V) := by
    funext r
    by_cases hr : r = Fin.last 6
    · simp only [O, selfStrongTarget, selfRadialOdd, ite_eq_left hr, map_zero, sub_zero, smul_zero]
    · simp only [O, selfStrongTarget, selfRadialOdd, ite_eq_right hr]
  rw [self_moment_pair_mass V, hE, hO]
  exact congrArg (· + ‖V (Fin.last 6)‖ ^ 2) (self_g_eighteen_parity_mass T (selfStrongTarget V))

end HarmonicMap
