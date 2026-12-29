import Extension.UniformDisk
import Mathlib.Data.Real.Pi.Bounds
open Real Finset
noncomputable section
namespace Signed
namespace Majorant
def x : ℝ := 0.052
def h : ℝ := 0.04
def v : ℝ := 0.26
def p : ℝ := (1+x)/2
def rem : ℝ := (9+6*x+5*x^2)/(1-x)^2-9-24*x
def O : ℝ := x*h/(1-x)/(2-9*h)+6*p*h/(1-2*h)+(1+6*x+5*x^2+2*x^3)*h/(1-x^2)/(1-3*h)
def J : ℝ := 2*x*h/(1-x)/(2-h)+(1+6*x+x^2)*h/(1-x^2)/(1-h)
def P : ℝ := (∏ i ∈ Finset.range 4, (1+h/(2-(2*(i:ℝ)+1)*h))/(1-x^2))-1
def W : ℝ := p^3+p^4*(3+x)/2+p^5*(9+8*x+3*x^2)/4
def B : ℝ := 2.38*(0.5+v*v/(1-v*v))
def even : ℝ := B+0.058+0.36/0.64*(0.058+0.202+0.11*(1.19+0.202)+2.38*x*x*2.22)
def lead : ℝ := v*8.45/2*√π*exp (-0.035-v*v/(1-x*x))
def major : ℝ := v/(1-0.2/(25*0.035))*(201/√π+10)*exp 100
set_option maxHeartbeats 2000000
lemma constants : 8.45 < 9-8*x-rem ∧ 1+24*x+rem < 2.38 ∧ O < 0.202 ∧ J < 0.058 ∧
    P < 0.11 ∧ W < 0.36 ∧ B+0.202 < 1.67 ∧ even < 1.67 := by
  norm_num [even,B,O,J,P,W,p,rem,v,x,h,prod_range_succ]
lemma sqrtPi : 1.77 < √π := by
  nlinarith [Real.pi_gt_d2,Real.sq_sqrt pi_pos.le,sqrt_nonneg π]
lemma leadBound : 1.75 < lead := by
  have e := Real.exp_bound (x:= -0.103) (by rw [abs_of_neg (by norm_num : (-0.103:ℝ)<0)];norm_num) (by decide : 0 < 5)
  rw [abs_le,abs_of_neg (by norm_num : (-0.103:ℝ)<0)] at e
  norm_num [sum_range_succ,Nat.factorial] at e
  have a : 0.902 < exp (-0.035-v*v/(1-x*x)) := by
    apply lt_of_lt_of_le _ (exp_le_exp.mpr (by norm_num [v,x] : (-0.103:ℝ) ≤ -0.035-v*v/(1-x*x)))
    norm_num
    linarith
  unfold lead v
  unfold v at a
  nlinarith [mul_le_mul sqrtPi.le a.le (by norm_num) (sqrt_nonneg π)]
lemma majorBound : major < 10^46 := by
  have e := Real.exp_bound (x:=1) (by norm_num) (by decide : 0 < 7)
  rw [abs_le] at e
  norm_num [sum_range_succ,Nat.factorial] at e
  have a : exp 100 ≤ (2.72:ℝ)^100 := by
    have t := pow_le_pow_left₀ (exp_pos 1).le (show exp 1 ≤ 2.72 by linarith) 100
    rwa [←Real.exp_nat_mul,Nat.cast_ofNat,mul_one] at t
  have q : 201/√π+10 ≤ 124 := by
    rw [←le_sub_iff_add_le,div_le_iff₀ (by positivity)]
    linarith [sqrtPi]
  unfold major v
  apply lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ) ≤ 0.26/(1-0.2/(25*0.035))))
    a (exp_pos _).le (by norm_num))
  norm_num
#print axioms constants
#print axioms leadBound
#print axioms majorBound
end Majorant
end Signed
