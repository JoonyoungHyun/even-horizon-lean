import Extension.ProductRate
import Extension.RationalRate
import Extension.Derivative
open Real Filter Topology
noncomputable section
namespace Signed
lemma second {e : ℕ} {x : ℝ} (he : e ≤ 1) (hx : Tendsto (y e) atTop (𝓝 x))
    (h : equation x = 0) :
    Tendsto (fun m : ℕ => √(m:ℝ)*(y e m-x)) atTop (𝓝 (104*x^2/(5-probLimit x))) := by
  have a : Tendsto (fun m => alpha (prob e m)) atTop (𝓝 8) := by
    have c : ContinuousAt alpha (1/2) := by unfold alpha;fun_prop (disch:=norm_num)
    simpa only [Function.comp_def,show alpha (1/2)=8 by norm_num [alpha]] using c.tendsto.comp (p_lim he)
  have b : Tendsto (fun m => deltaB (prob e m)) atTop (𝓝 16) := by
    have c : ContinuousAt deltaB (1/2) := by unfold deltaB;fun_prop (disch:=norm_num)
    simpa only [Function.comp_def,show deltaB (1/2)=16 by norm_num [deltaB]] using c.tendsto.comp (p_lim he)
  have v := vLimit hx
  have t := ((hx.mul ((vRate he hx).add (hx.mul ((a.mul v).sub (b.mul (v.const_sub 1)))))).add
    ((U_lim.mul (eLimit hx)).mul ((rem_rate he).add ((hx.mul (a.add b)).div_const 2)))).add
    ((productRate he hx).div_const 2)
  have r : x*(5-probLimit x)=1/2*u*exp (-x^2) := sub_eq_zero.mp h
  have d : 5-probLimit x ≠ 0 := by
    intro g
    rw [g,mul_zero] at r
    exact (show 0 < 1/2*u*exp (-x^2) from mul_pos (mul_pos (by norm_num) upos) (exp_pos _)).ne r
  apply eqRate h d hx
  rw [show x*(0+x*(8*probLimit x-16*(1-probLimit x))) + u*exp (-x^2)*(0+x*(8+16)/2)+0/2 =
    104*x^2 by linear_combination -24*x*r] at t
  apply t.congr'
  filter_upwards [eventually_ge_atTop 50] with m hm
  obtain ⟨lo,hi⟩ := p_bounds he hm
  have s := scaledEq he hm
  unfold mix at s
  rw [show da (prob e m)=4-bias (prob e m)*alpha (prob e m) by linarith [coeffA hi],
      show db (prob e m)=5+bias (prob e m)*deltaB (prob e m) by linarith [coeffB (by linarith : 0 < prob e m)]] at s ⊢
  unfold equation E
  unfold y at s ⊢
  linear_combination -√(m:ℝ)*s
#print axioms second
end Signed
