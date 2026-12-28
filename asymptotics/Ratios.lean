import Sandwich
open Filter Topology
namespace EvenProof
noncomputable section
set_option maxHeartbeats 2000000
def js (v p : ℝ) := (8*p^3-10*p^2+p+2+v*(-12*p^3+30*p^2-15*p)+v^2*(4*p^3-20*p^2+26*p-8)) /
  (2*p*(1-p)*(1+2*v)*(2-v))
def ks (v p : ℝ) := (-32*p^5+60*p^4-4*p^3-34*p^2+5*p+4+
  v*(-90*p^4+198*p^3-108*p^2-24*p+18)+v^2*(8*p^5+30*p^4-194*p^3+226*p^2-95*p+14)+
  v^3*(48*p^3-108*p^2+66*p-12)) / (2*p*(1-p)*(1+2*v)*(2-v)*(1+3*v))
def cs (v p : ℝ) := (1+2*v)/((4+2*v)*(p*(1-p)))
lemma rescale (x p : ℝ) (h : 0 < x) :
    J x p = js x⁻¹ p ∧ KB x p = ks x⁻¹ p ∧ (x+2)/((4*x+2)*(p*(1-p))) = cs x⁻¹ p := by
  unfold J KB H jump kb js ks cs
  constructor
  · rw [←mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero h.ne'))]
    congr 1 <;> field_simp <;> ring
  constructor
  · rw [←mul_div_mul_left _ _ (pow_ne_zero 3 (inv_ne_zero h.ne'))]
    congr 1 <;> field_simp <;> ring
  · rw [←mul_div_mul_left _ _ (inv_ne_zero h.ne')]
    congr 1 <;> field_simp
lemma limits (hp : Tendsto pe atTop (𝓝 (1/2))) (j : ℕ) :
    Tendsto (fun m => js (↑(m-j) : ℝ)⁻¹ (pe m)) atTop (𝓝 1) ∧
    Tendsto (fun m => ks (↑(m-j) : ℝ)⁻¹ (pe m)) atTop (𝓝 (1/4)) ∧
    Tendsto (fun m => cs (↑(m-j) : ℝ)⁻¹ (pe m)) atTop (𝓝 1) := by
  have v : Tendsto (fun m : ℕ => (↑(m-j) : ℝ)⁻¹) atTop (𝓝 0) := by
    have t : Tendsto (fun m : ℕ => m-j) atTop atTop := by
      apply tendsto_atTop.2
      intro n
      filter_upwards [eventually_ge_atTop (n+j)] with m hm
      omega
    exact (tendsto_natCast_atTop_atTop.comp t).inv_tendsto_atTop
  have z := v.prodMk_nhds hp
  have a : ContinuousAt (fun t : ℝ × ℝ => js t.1 t.2) (0,1/2) := by
    unfold js; fun_prop (disch := norm_num)
  have b : ContinuousAt (fun t : ℝ × ℝ => ks t.1 t.2) (0,1/2) := by
    unfold ks; fun_prop (disch := norm_num)
  have c : ContinuousAt (fun t : ℝ × ℝ => cs t.1 t.2) (0,1/2) := by
    unfold cs; fun_prop (disch := norm_num)
  have aj := a.tendsto.comp z
  have bk := b.tendsto.comp z
  have cc := c.tendsto.comp z
  simp only [Function.comp_def,show js 0 (1/2) = 1 by norm_num [js]] at aj
  simp only [Function.comp_def,show ks 0 (1/2) = 1/4 by norm_num [ks]] at bk
  simp only [Function.comp_def,show cs 0 (1/2) = 1 by norm_num [cs]] at cc
  exact ⟨aj,bk,cc⟩
#print axioms limits
end
end EvenProof
