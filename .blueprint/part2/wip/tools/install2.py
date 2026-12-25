import re
L='C:/Users/27621/AppData/Local/Temp/claude/s/058119229284/scratchpad/p2/lib/P2/'; R='D:/27621/lean/HarmonicMap/HarmonicMap/'
M={'ColumnForms':'Link/ColumnForms','ColumnFormula':'SixSphere/ColumnFormula','OmittedColumns':'SixSphere/OmittedColumns','LinearHeight':'SixSphere/LinearHeight','EightScalar':'SixSphere/EightScalar','FirstColumn':'SixSphere/FirstColumn','EightColumns':'SixSphere/EightColumns'}
D={'ColumnForms':'''/-!
# Forms on the columns `q b - y V`

Bilinear identities for the shifted Jacobi form and the scalar form of a smooth link: products of a
field with a height `u · b`, and pairings with linear functions. They are used in the column formula
(`main.tex` lines 1237–1262).
-/''','ColumnFormula':'''/-!
# The column formula

`main.tex` lines 1237–1282, (E.8) and (E.9). For the function `V = N ξ + w₀ - χ u`,
`χ = χ₀ + ⟨ξ, a⟩`, and a unit vector `b` perpendicular to the range of `N`, the energy of the column
`q b - y V`, `q = u · V`, `y = u · b`, is compared with that of its scalar part `q`. The bound
`column_excess_ge` is used in II.2, II.5.1 and II.6.
-/''','OmittedColumns':'''/-!
# Omitting columns from a trace

If every column in a set of `k - r` orthonormal target directions has at least the energy of its
scalar part, then the reduced trace `H^{[r]}` is nonnegative on a stable link (`main.tex` lines
1220–1236). Also an energy bound by degrees for functions on `S⁶`.
-/''','EightScalar':'''/-!
# Scalar inequalities for the test with eight columns

`main.tex` lines 1316–1349: the lower bound for the constant `χ₀` of the test (E.10) and the bound
for one omitted column.
-/''','FirstColumn':'''/-!
# One omitted column of the test (E.10)

`main.tex` lines 1283–1349: an orthonormal basis of the target adapted to a subspace, the test
function as a column field, and the lower bound for the energy of an omitted column.
-/'''}
def rep(s,a,b,n=1):
    assert s.count(a)>=1,a.encode('ascii','replace'); return s.replace(a,b)
for m,dst in M.items():
    s=open(L+m+'.lean',encoding='utf-8').read()
    if m in D: s=rep(s,'\nopen MeasureTheory' if '\nopen MeasureTheory' in s else '\n@[expose]','\n'+D[m]+'\n'+('\nopen MeasureTheory' if '\nopen MeasureTheory' in s else '\n@[expose]'))
    s=re.sub(r'public import P2\.(\w+)',lambda g:'public import HarmonicMap.'+M[g.group(1)].replace('/','.'),s)
    if m=='ColumnForms': s=rep(s,'=> (⟪u ξ, b⟫ : ℝ) := continuous_sphere_restrict cy','=> (⟪u ξ, b⟫ : ℝ) :=\n    continuous_sphere_restrict cy')
    if m=='ColumnFormula':
        i=s.index('/-- The function `F - χ u` of the test array'); j=s.index('/-- `F - χ u` is smooth.')
        s=s[:i]+s[j:]
        s=rep(s,'public import HarmonicMap.Link.ColumnForms','public import HarmonicMap.Defs.ColumnField\npublic import HarmonicMap.Link.ColumnForms')
        s=s.replace('=> u ξ := continuous_sphere_restrict hU.continuousOn','=> u ξ :=\n    continuous_sphere_restrict hU.continuousOn').replace('=> V ξ := continuous_sphere_restrict hV.continuousOn','=> V ξ :=\n    continuous_sphere_restrict hV.continuousOn')
        s=s.replace('fun i _ => (((contDiffOn_conformalField hU _).continuousOn.comp_continuous','fun i _ =>\n      (((contDiffOn_conformalField hU _).continuousOn.comp_continuous')
        s=rep(s,'on the sphere: the bound for the mixed derivative (`main.tex` line 1278).','on the sphere: the bound for the mixed derivative\n(`main.tex` line 1278).')
        s=rep(s,'‖t • conformalField u (e i) ξ - (3 : ℝ) • conformalField (fun ζ => N ζ) (e i) ξ‖ ^ 2','‖t • conformalField u (e i) ξ\n      - (3 : ℝ) • conformalField (fun ζ => N ζ) (e i) ξ‖ ^ 2')
        s=rep(s,"`f = ⟨ξ, a⟩`, `χ = χ₀ + f`, `y = u · b`, and the retained\n","`f = ⟨ξ, a⟩`, `χ = χ₀ + f`, `y = u · b`, and\nthe retained ")
    if m=='FirstColumn': s=rep(s,'columnField u ((normalizedHarmonic u).comp (sourceDiag e fun i => T.a + T.p i))','columnField u\n      ((normalizedHarmonic u).comp (sourceDiag e fun i => T.a + T.p i))')
    open(R+dst+'.lean','w',encoding='utf-8',newline='\n').write(s)
open(R+'Defs/ColumnField.lean','w',encoding='utf-8',newline='\n').write('''module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The function of a test array

`main.tex` lines 1213–1219 and 1237–1240.
-/

open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F]

/-- The function `F - χ u` of a test array with `F = N ξ + w₀` and `χ = χ₀ + ⟨ξ, a⟩`
(`main.tex` lines 1213–1219). -/
noncomputable def columnField (u : E → F) (N : E →L[ℝ] F) (w₀ : F) (a : E) (χ₀ : ℝ) : E → F :=
  fun ξ => N ξ + w₀ - (χ₀ + ⟪ξ, a⟫) • u ξ

end HarmonicMap
''')
p='D:/27621/lean/HarmonicMap/HarmonicMap.lean'; s=open(p,encoding='utf-8').read()
s=rep(s,'import HarmonicMap.Link.ArrayLinear\n','import HarmonicMap.Link.ArrayLinear\nimport HarmonicMap.Link.ColumnForms\n')
s=rep(s,'import HarmonicMap.SixSphere.EightColumns\n','import HarmonicMap.Defs.ColumnField\n'+''.join('import HarmonicMap.SixSphere.%s\n'%x for x in ('ColumnFormula','OmittedColumns','LinearHeight','EightScalar','FirstColumn','EightColumns')))
open(p,'w',encoding='utf-8',newline='\n').write(s)
