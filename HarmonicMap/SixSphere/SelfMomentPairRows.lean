module

public import HarmonicMap.SixSphere.SelfMomentPairRadial
public import HarmonicMap.SixSphere.SelfMomentPairSplit

/-!
# The three blocks of a pairing

III.3E.5–6, `main.tex` lines 13411–13455. Leave the weak row
unchanged and separate the strong pairings by reflection. In the
cubic, even angular degree corresponds to odd reflection parity.
-/

open MeasureTheory Metric Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The two strong parity blocks and the pairing on the last row. -/
theorem self_moment_pair_rows (e : OrthonormalBasis (Fin 7) ℝ 𝔼) {T : 𝓛 →ₗᵢ[ℝ] 𝓛}
    (hT : Function.Involutive T)
    (hm : ∀ i φ, T (sphereMul 6 (e i) φ) =
      (if Fin.last 6 = i then (-1 : ℝ) else 1) • sphereMul 6 (e i) (T φ))
    (g a : ℝ) (t d : Fin 6 → ℝ) (U V : Fin 7 → 𝓛) :
    let E := fun A => selfStrongTarget (selfRadialEven T A)
    let O := fun A => selfStrongTarget (selfRadialOdd T A)
    selfMomentPair e g a t d U V = selfMomentPair e g a t d (E U) (E V) +
      selfMomentPair e g a t d (O U) (O V) + selfMomentPair e g a t d (selfWeakTarget U) V := by
  intro E O
  have he (A : Fin 7 → 𝓛) : selfRadialEven T (selfStrongTarget A) = E A := by
    funext i
    simp only [E, selfStrongTarget, selfRadialEven]
    split <;> simp
  have ho (A : Fin 7 → 𝓛) : selfRadialOdd T (selfStrongTarget A) = O A := by
    funext i
    simp only [O, selfStrongTarget, selfRadialOdd]
    split <;> simp
  rw [self_moment_pair_target, self_moment_pair_radial e hT hm g a t d (selfStrongTarget U),
    he, he, ho, ho]

end HarmonicMap
