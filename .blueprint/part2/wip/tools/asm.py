import re,json
B='C:/Users/27621/AppData/Local/Temp/claude/s/058119229284/scratchpad/p2/'; L=B+'lib/P2/'
rd=lambda n: open(L+n+'.lean',encoding='utf-8').read()
def wr(n,s): open(L+n+'.lean','w',encoding='utf-8',newline='\n').write(s)
def body(n):
    s=rd(n); i=s.index('namespace HarmonicMap')+len('namespace HarmonicMap\n'); j=s.rindex('end HarmonicMap')
    b=s[i:j]
    b=re.sub(r'local notation "𝔼 " n:max => .*\n','',b)
    k=re.search(r'^(/-- |theorem |include )',b,flags=re.M).start()
    return b[k:].strip('\n')+'\n'
R=[('integral_ci_inv_w','integral_coord_div_weightedOdd'),('integral_ci_inv_G','integral_coord_div_firstHarmonic'),('integral_ci_w','integral_coord_weightedOdd'),('integral_ci_G','integral_coord_firstHarmonic'),('integral_ci_clm','integral_coord_clm'),
('integrable_ci_inv_w','integrable_coord_div_weightedOdd'),('integrable_ci_inv_G','integrable_coord_div_firstHarmonic'),('integrable_ci_w','integrable_coord_weightedOdd'),('integrable_ci_G','integrable_coord_firstHarmonic'),
('measurable_hfun','measurable_gammaResidual'),('integrable_hfun_sq','integrable_gammaResidual_sq'),('h_sq_integral','integral_gammaResidual_sq'),('memLp_hfun','memLp_gammaResidual'),('h_ortho','integral_gammaResidual_mul'),
('u_comp','link_coord'),('moment_cc_div','integral_coord_mul_div'),('moment_cc','integral_coord_mul'),('firstHarmonic_u_odd_comp','firstHarmonic_coord_oddPart'),('firstHarmonic_comp','firstHarmonic_coord'),('clm_expand','clm_coord_expand'),
('firstHarmonicMM_apply','firstHarmonic_weightedOdd_sub'),('continuous_G_comp','continuous_firstHarmonic_coord'),('sub_smul_comp','coord_sub_smul'),('sub_comp','coord_sub'),('normSq_V_basis','normSq_normalizedHarmonic_basis'),
('even_contraction_pointwise','sq_mul_evenContraction_le'),('even_contraction_integral_bound','sq_mul_evenContractionMass_le'),('even_contraction_defect_bound','evenContractionMass_le_defect'),
('continuous_evenPart_comp','continuous_evenPart_coord'),('continuous_oddPart_comp','continuous_oddPart_coord'),('evenPart_comp_moment_zero','integral_coord_evenPart'),('weightedOdd_comp','weightedOdd_coord')]
def ren(s):
    for a,b in R: s=re.sub(r'\b'+a+r'\b',b,s)
    s=re.sub(r'\bcontinuous_evenPart hu\b','continuous_evenPart_sphere hu',s); s=re.sub(r'\bcontinuous_oddPart hu\b','continuous_oddPart_sphere hu',s)
    s=s.replace('(continuous_link hu)','(continuous_sphere_restrict hu.contDiffOn.continuousOn)')
    s=s.replace('← even_add_odd u ξ','← evenPart_add_oddPart (u := u) ξ')
    s=s.replace('rw [inner_self_basis]','rw [e.inner_eq_one]').replace('rw [inner_self_basis] at h','rw [e.inner_eq_one] at h').replace('inner_self_basis','e.inner_eq_one')
    s=re.sub(r'(theorem (?:continuous_firstHarmonic_coord|integral_coord_firstHarmonic|integral_coord_div_firstHarmonic|integrable_coord_div_firstHarmonic|integrable_coord_firstHarmonic)) \(_?hu : IsSmoothLink 6 k u\) ',r'\1 ',s)
    s=s.replace('(continuous_firstHarmonic_coord hu α)','(continuous_firstHarmonic_coord α)')
    s=re.sub(r'\b(integral_coord_firstHarmonic|integrable_coord_firstHarmonic) \(e := e\) hu i α',r'\1 (u := u) (e := e) i α',s)
    s=re.sub(r'\b(integral_coord_div_firstHarmonic|integrable_coord_div_firstHarmonic) hu hF',r'\1 hF',s)
    s=re.sub(r'\*\*D\d+(?:, fact \d)?\.\*\* ','',s).replace(' (frame coordinate form of D4)','').replace(' (I₃)','').replace(' (I₄)','').replace(' (I₁)','').replace(' (I₂)','').replace(' (A0 decomposition for `w - a V`)','').replace(' (D9)','').replace('  -- D11\n','').replace('-- Y bound (DB)','-- Y bound')
    return s
def hdr(imps,title,text,var):
    return 'module\n\n'+''.join('public import '+i+'\n' for i in imps)+'\n/-!\n# '+title+'\n\n'+text+'\n-/\n\nopen MeasureTheory Metric Filter\nopen scoped RealInnerProductSpace\n\n@[expose] public section\n\nnamespace HarmonicMap\n\n/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/\nlocal notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))\n\n'+var+'\n'
VAR='variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}\n  {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))} {x : Fin 7 → ℝ}\n'
NOT='''Notation in the comments: `V = normalizedHarmonic u`, `φ = |V|`, `c_i = ⟨e_i, ξ⟩`, `Γ_i = 7 ∫ c_i²/φ`,
`h_i = c_i (φ⁻¹ / Γ_i - 1)`, `w = φ z_o` (`weightedOdd u`), and `G` is the first harmonic of `w`.'''
# 1 : integrability of coordinate products
s=rd('AxisIntegrability')
if 'axis_mul_div_integrable' not in s:
    s=s[:s.rindex('end HarmonicMap')]+body('Stub_AxisDeps')+'\nend HarmonicMap\n'; wr('AxisIntegrability',s)
s=rd('AngularVariance').replace('public import P2.Stub_AxisDeps\n','public import P2.AxisInequalities\n'); wr('AngularVariance',s)
# 2 : cross moments
d10a=body('Work_D10a'); i=d10a.index('/-- `⟨e_i, e_i⟩ = 1`. -/'); j=d10a.index('/-- `∫ ⟨e_i, ξ⟩² = 1/7`. -/'); d10a=d10a[:i]+d10a[j:]
wr('AxisCrossMoment',hdr(['P2.AxisInequalities','HarmonicMap.SixSphere.AngularFrame','HarmonicMap.SixSphere.EvenOddPart','HarmonicMap.SixSphere.AngularLength','HarmonicMap.Sphere.Moments'],
 'Moments of the coordinates against the inverse length','`main.tex` lines 3303–3412. In a singular frame the functions `h_i` are orthogonal, are in `L²`, and\n`7 ∫ h_i² = χ_i / Γ_i² - 1`.\n\n'+NOT,VAR)
 +ren('\n'.join([body('Work_frameint'),d10a,body('Work_D10b'),body('Work_fhc'),body('Work_D10c')]))+'\nend HarmonicMap\n')
p=body('Work_par'); i=p.index('/-- Continuity of `weightedOdd u'); j=p.index('/-- `⟨p ξ, z ξ⟩ = 0`'); cw=p[i:j]
wr('WeightedOddMoment',hdr(['P2.AxisCrossMoment'],'The first harmonic of the weighted odd part','`main.tex` lines 3303–3412. The first harmonic `G` of `w = φ z_o` satisfies\n`G e_i = Γ_i⁻¹ A e_i - 7 ∫ h_i (w - G)`, and `∫ |w - a V|²` splits into the tail `∫ |w - G|²` and\n`(1/7) ∑ |G e_i - a V e_i|²`.\n\n'+NOT,VAR)
 +ren('\n'.join([cw,body('Work_D10d'),body('Work_D10e'),body('Work_D12a'),body('Work_D12b')]))+'\nend HarmonicMap\n')
wr('InverseDefect',hdr(['P2.WeightedOddMoment','P2.AngularVariance','HarmonicMap.SixSphere.TensorLink'],'The two estimates (E.ID) for the inverse of the angular weight','`main.tex` lines 3303–3412. For an admissible constant `C` of the inverse moments,\n`∫ |w - a_* V|² ≤ s C (ℐ + 18 ℱ)` and `∫ ⟨V, p⟩² ≤ C (ℐ + 18 ℱ)`, where `w = |V| z_o`, `ℐ` is the\nangular defect and `ℱ` the mass of `w` above degree one.',VAR)
 +ren('\n'.join([body('Work_D12c'),body('Work_D13'),body('Work_D13b')]))+'\nend HarmonicMap\n')
s=rd('InverseDefect')
s=s.replace('rw [firstHarmonic_eq_smul_normalized hs (e i)]; rfl','rw [firstHarmonic_eq_smul u hs]; rfl').replace('have := normSq_evenPart_add_oddPart hu hξ; nlinarith','have := (normSq_evenPart_add_oddPart hu hξ).1; nlinarith')
wr('InverseDefect',s)
s=rd('WeightedOddMoment')
s=s.replace('include e in\n/-- `firstHarmonic` of','/-- `firstHarmonic` of').replace('include e in\n/-- Linearity of','/-- Linearity of').replace('firstHarmonic_weightedOdd_sub (e := e) hu','firstHarmonic_weightedOdd_sub hu').replace('firstHarmonic_clm (e := e) (','firstHarmonic_clm (')
a='    firstHarmonic (fun ξ => L ξ) y = L y := by\n'; assert s.count(a)==1
s=s.replace(a,a+'  obtain ⟨e, -⟩ : ∃ e : OrthonormalBasis (Fin 7) ℝ (𝔼 6), True :=\n    ⟨EuclideanSpace.basisFun (Fin 7) ℝ, trivial⟩\n')
s=s.replace('  rw [firstHarmonic_coord_oddPart hu i α]','  rw [firstHarmonic_coord_oddPart hu i α]')
wr('WeightedOddMoment',s)
F=json.load(open(B+'py/fin.json'))
F.update({'AxisCrossMoment':'SixSphere/AxisCrossMoment','WeightedOddMoment':'SixSphere/WeightedOddMoment','InverseDefect':'SixSphere/InverseDefect'}); json.dump(F,open(B+'py/fin.json','w'),indent=0)
