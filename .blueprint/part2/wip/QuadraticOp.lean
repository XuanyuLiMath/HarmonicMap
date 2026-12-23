module

public import HarmonicMap.Defs.HarmonicLadder

/-!
# The second-order multiplication operator `∑ cᵢ mᵢ²`

`main.tex` lines 2890–2900. For a finite family of operators `m i` and real weights `c i`,
`quadraticOp m c = ∑ i, c i • (m i ∘L m i)`. When each `m i` is multiplication by the coordinate
`⟨ξ, e i⟩` on `L²(Sᵈ)`, this is multiplication by the degree-two polynomial `∑ i, c i ⟨ξ, e i⟩²`;
it is the operator that couples harmonic degrees differing by two.
-/

@[expose] public section

namespace HarmonicMap

/-- `∑ᵢ cᵢ mᵢ²`; for `m i =` multiplication by `⟨ξ, e i⟩` this is multiplication by
`∑ i, c i ⟨ξ, e i⟩²`. -/
noncomputable def quadraticOp {𝓗 ι : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]
    [Fintype ι] (m : ι → 𝓗 →L[ℝ] 𝓗) (c : ι → ℝ) : 𝓗 →L[ℝ] 𝓗 :=
  ∑ i, c i • (m i ∘L m i)

end HarmonicMap
