module

public import HarmonicMap.Defs.SelfMLBalance

/-!
# The three positive coefficients in (FL3)

III.7C.2–4 of `main.tex`. The preceding comparison fixes
the trace and skew estimates. This step adds the symmetric
coefficient and the range of the trace coefficient.
-/

open MeasureTheory Metric Set Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

@[expose] public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The additional bounds for the two remaining rows in (FL3). -/
def selfMNBounds (p l R g m hB β : ℝ) : Prop :=
  let y := p ^ 2
  let δ := 0.05 + 0.19 * y
  let δ₁ := 0.08 * (R + 10 * l)
  let t := (g + δ + δ₁) / (1 - m)
  let c := max (40 * m - 6.72) 0
  let C := 28 * g + 1 + 3.60 * y + 30 * δ₁
  let ν := g / (4 * C)
  let ξ := g / (4 * selfLQY p g δ c)
  let ζ := g / (4 * selfLQZ p g δ c)
  let Y := selfLQMuY p g δ c
  let Z := selfLQMuZ p g δ c
  let u := hB + 0.494 * y * Real.sqrt g
  let X := 13.24 - 3.78 * y + (5.57 + 3.27 * p) * g -
    (10.33 - 0.26 * p) * R - (4.72 - 1.26 * p) * (10 * l)
  let V := (4.56 + 0.70 * t) * t
  let D := V + 7.12 * t + 0.885 * selfMGC ^ 2 / selfMGD
  let k := 0.885 * selfMGC / D
  let Q := V + 0.885 * selfMGD - 0.885 * selfMGC * k
  (0 < X ∧ X ≤ 28) ∧
    V ≤ 4 - 4 * β - u - g * (17 * Y + 24 * Z) + selfMIMin p ν ξ ζ + 11.68 * t ∧
    0 < V ∧ 0 < D ∧ 10 * t < Q

/-- The additional bounds evaluated on the frame of the comparison. -/
def selfMNBalance (u : 𝔼 → 𝔼) (e f : OrthonormalBasis (Fin 7) ℝ 𝔼)
    (α x : Fin 7 → ℝ) : Prop :=
  let M₀ := 75 * Real.pi / 256
  let ρ₀ := (∑ i : Fin 6, α i.castSucc) / 6
  let S₀ := (Real.sqrt 6 / (7 * M₀)) • diagonal (fun i : Fin 6 => α i.castSucc - ρ₀)
  let p := 52 * ‖S₀‖ / 6.85
  let a := e (Fin.last 6)
  let b₀ := (14 : ℝ) • (∫ ξ, (⟪(ξ : 𝔼), a⟫ ^ 2 - 1 / 7) • u ξ ∂μ)
  let π₀ : 𝔼 → 𝔽 := fun ξ => WithLp.toLp 2 (fun i : Fin 6 => (⟪ξ, f i.castSucc⟫ : ℝ))
  let b := π₀ b₀
  let v := π₀ (sphereAverage u) + (0.2 : ℝ) • b
  let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
  let β := (⟪b₀, f (Fin.last 6)⟫ : ℝ)
  let y₀ := (⟪sphereAverage u, f (Fin.last 6)⟫ : ℝ)
  let R := (0.15 * β ^ 2 + 6.5 * y₀ ^ 2) / 0.03857
  let l := α (Fin.last 6) ^ 2
  let δ := α (Fin.last 6) * (β + 95 * y₀)
  let j := (0.74 : ℝ) • b - (4.25 : ℝ) • v
  let hB := min (min (1 + 0.60 * g)
    (488.28125 * ‖j‖ ^ 2 * (Real.sqrt l + 0.369 * Real.sqrt R) ^ 2))
    (1.007 - 0.35 * p ^ 2 + 0.085 * (10 * l))
  let ℓ := x (Fin.last 6)
  let w := spread x - (1 - ℓ) ^ 2 / 6
  let m := Real.sqrt w
  selfMNBounds p l R g m hB (δ ^ 2 / (4.52 - 2.23 * p ^ 2))

end HarmonicMap
