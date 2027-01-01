#!/usr/bin/env python3
"""Generate exact Bernstein certificates. Lean checks every identity independently."""
import sympy as s
v=s.symbols('v'); c=1-v
R=s.expand((5+7*c+8*s.chebyshevt(2,c)+3*s.chebyshevt(3,c)+4*s.chebyshevt(4,c)+8*s.chebyshevt(5,c)+s.chebyshevt(6,c))/36)
B=s.expand(v*(16*c**4-16*c**3-16*c**2+14*c+5)/18)
N=s.expand(R**2+(1-c**2)*B**2)
def expr(p):
 return str(p).replace('**','^')
def rational(q):
 q=s.Rational(q)
 return f'({q.p} / {q.q} : ℝ)' if q.q!=1 else f'({q.p} : ℝ)'
def cert(name,p,a,b,claim,unfold):
 a,b=s.Rational(a),s.Rational(b)
 x=s.symbols('x');p=s.Poly(p,v)
 px=s.Poly(p.as_expr().subs(v,a+(b-a)*x),x);n=px.degree()
 coeffs=[s.simplify(sum(px.nth(j)*s.binomial(i,j)/s.binomial(n,j) for j in range(i+1))*s.binomial(n,i)/(b-a)**n) for i in range(n+1)]
 assert min(coeffs)>=0
 rhs=' +\n    '.join(f'{rational(q)} * (v - {rational(a)})^{i} * ({rational(b)} - v)^{n-i}' for i,q in enumerate(coeffs) if q)
 target=expr(p.as_expr())
 print(f'theorem {name} (v : ℝ) (ha : {rational(a)} ≤ v) (hb : v ≤ {rational(b)}) : {claim} := by')
 print(f'  have hL : 0 ≤ v - {rational(a)} := sub_nonneg.mpr ha\n  have hR : 0 ≤ {rational(b)} - v := sub_nonneg.mpr hb')
 print(f'  have hc : 0 ≤ ({target}) := by\n    rw [show ({target}) = (\n    {rhs}) by ring]\n    positivity')
 print(f'  unfold {unfold}\n  nlinarith only [hc]\n')
print('''import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

namespace AntiInductiveDice
open Complex
noncomputable section
-- v = 1 - cos t; the imaginary part is sin t * B(v).
''')
print('def R (v : ℝ) : ℝ := '+expr(R))
print('def B (v : ℝ) : ℝ := '+expr(B))
print('def N (v : ℝ) : ℝ := '+expr(N))
print('theorem N_eq (v : ℝ) : N v = R v^2 + (1-(1-v)^2)*B v^2 := by unfold N R B; ring\n')
cert('R_pos', R-s.Rational(1,8),0,s.Rational(1,8),'1/8 ≤ R v','R')
cert('R_lower',R-(1-12*v),0,s.Rational(1,8),'1-12*v ≤ R v','R')
cert('B_lower',B-v/6,0,s.Rational(1,8),'v/6 ≤ B v','B')
cert('B_upper',2*v/9-B,0,s.Rational(1,8),'B v ≤ 2*v/9','B')
cert('N_local',s.expand((1-6*v)**2-N),0,s.Rational(1,8),'N v ≤ (1-6*v)^2','N')
for i,(a,b) in enumerate([(s.Rational(3,25),s.Rational(1,4)),(s.Rational(1,4),s.Rational(1,2)),(s.Rational(1,2),1),(1,s.Rational(3,2)),(s.Rational(3,2),2)]):
 cert(f'N_far{i}',s.Rational(1,4)-N,a,b,'N v ≤ 1/4','N')
print('''theorem N_far (v : ℝ) (ha : 3/25 ≤ v) (hb : v ≤ 2) : N v ≤ 1/4 := by
  by_cases h₁ : v ≤ 1/4
  · exact N_far0 v ha h₁
  by_cases h₂ : v ≤ 1/2
  · exact N_far1 v (by linarith) h₂
  by_cases h₃ : v ≤ 1
  · exact N_far2 v (by linarith) h₃
  by_cases h₄ : v ≤ 3/2
  · exact N_far3 v (by linarith) h₄
  · exact N_far4 v (by linarith) hb

def phi (t : ℝ) : ℂ := ⟨R (1-Real.cos t), Real.sin t * B (1-Real.cos t)⟩
theorem phi_norm_sq (t : ℝ) : ‖phi t‖^2 = N (1-Real.cos t) := by
  rw [← Complex.normSq_eq_norm_sq, N_eq]
  simp only [phi, Complex.normSq_apply]
  have h : 1-(1-(1-Real.cos t))^2 = Real.sin t^2 := by nlinarith [Real.sin_sq_add_cos_sq t]
  rw [h]
  ring
''')
print('end\nend AntiInductiveDice')
