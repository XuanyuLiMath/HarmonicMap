module

public import HarmonicMap.SixSphere.SelfMomentPairDegree
public import HarmonicMap.SixSphere.SelfMomentPairLinear
public import HarmonicMap.SixSphere.SelfMomentPairRows
public import HarmonicMap.SixSphere.SelfMomentPairReverse

/-!
# Low pairings after target and reflection splitting

III.3E.5, `main.tex` lines 13404–13442. Split the retained
degree-four mass along exactly the same projections that are
used in its pairing with the cubic.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The tail estimate with all three contributions to the two cubic pairings visible. -/
theorem self_moment_pair_tail {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α : Fin 7 → ℝ}
    (hA : ∀ i, (firstHarmonic u).adjoint (f i) = α i • e i)
    {T : 𝓛 →ₗᵢ[ℝ] 𝓛} (hT : Function.Involutive T)
    (h₀ : ∀ φ ∈ sphericalHarmonic 6 0, T φ = φ)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    (b v : Fin 6 → ℝ) (m : ℝ) {β : ℝ} (hβ : 0 ≤ β) (hβ' : β ^ 2 ≤ 1)
    (hn : 12 * (∑ i, b i ^ 2) + 168 * (∑ i, v i ^ 2) = 1) :
    let t := fun i => 0.6 * b i + 8 * v i
    let d := fun i => -0.5 * b i
    let J := fun n r => harmonicProj 6 n (fun ξ => ⟪u ξ, f r⟫)
    let r := Fin.last 6
    let E := fun j => selfStrongTarget (selfRadialEven T (J j))
    let O := fun j => selfStrongTarget (selfRadialOdd T (J j))
    let n := degreeMass u
    let P := fun j => selfWeakTarget (J j)
    let H := selfWeakTarget (selfRadialOdd T (J 2))
    (16.1 + 6 * m) * (β ^ 2 * (selfOddMass (E 4) + selfOddMass (O 4) + ‖J 4 r‖ ^ 2)) ≤
      β ^ 2 * selfMomentTail m n + 18.8 * n 5 +
      0.60 * (∑' i : ℕ, sphericalEigenvalue 6 (2 * i + 7) * n (2 * i + 7)) +
      β * (selfMomentPair e (-6) (-7) t d (J 0) (J 1) +
        (selfMomentPair e 8 0 t d (E 2) (J 1) + selfMomentPair e 8 0 t d H (J 1)) +
        (selfMomentPair e (-10) 9 t d (E 2) (E 3) + selfMomentPair e (-10) 9 t d (O 2) (O 3) +
          selfMomentPair e (-10) 9 t d (P 2) (J 3)) +
        (selfMomentPair e 12 20 t d (E 4) (E 3) + selfMomentPair e 12 20 t d (O 4) (O 3) +
          selfMomentPair e 12 20 t d (P 4) (J 3))) := by
  intro t d J r E O n P H
  have hJ (i) : J 4 i ∈ sphericalHarmonic 6 4 := harmonicProj_mem _ _ _
  have h₄ : degreeMass u 4 = selfOddMass (E 4) + selfOddMass (O 4) + ‖J 4 r‖ ^ 2 :=
    (self_rotation_mass hu f 4).symm.trans (self_moment_pair_degree e hT h₀ hm hJ).2.2
  have h := self_moment_pair_reverse hu hharm e f b v m hβ hβ' hn
  dsimp only at h
  rw [h₄, self_moment_pair_linear hu hA hT h₀ hm,
    self_moment_pair_rows e hT hm (-10) 9, self_moment_pair_rows e hT hm 12 20] at h
  exact h

end HarmonicMap
