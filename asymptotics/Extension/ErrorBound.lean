import Extension.Identity
open Real MeasureTheory Filter Topology Set
noncomputable section
namespace Signed
lemma L_error (s : ℝ) : |L s - power 1 s / 8| ≤ power 2 s / 16 := by
  by_cases h : 0 < s
  · let y := exp (-s/2)
    have yp : 0 < y := exp_pos _
    have yl : 1-y ≤ s/2 := by unfold y;linarith [add_one_le_exp (-s/2)]
    have yu : s/2*y ≤ 1-y := by
      have a := mul_le_mul_of_nonneg_right (add_one_le_exp (s/2)) yp.le
      have b : exp (s/2)*y = 1 := by unfold y;rw [←exp_add,show s/2+-s/2=0 by ring,exp_zero]
      linarith
    have k := mul_le_mul_of_nonneg_left yl h.le
    have z := mul_nonneg (sq_nonneg s) yp.le
    simp only [power,indicator_of_mem (mem_Ioi.mpr h),sub_self,rpow_zero,Gamma_one,div_one,
      show (2:ℝ)-1=1 by norm_num,rpow_one,show Gamma 2=1 by rw [show (2:ℝ)=1+1 by norm_num,Gamma_add_one (by norm_num),Gamma_one,mul_one],L,if_pos h]
    change |(1-y)/(2*s*(1+y))-1/8| ≤ s/16
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le,le_div_iff₀ (by positivity)]
      linarith
    · rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
      linarith
  · simp [power,L,h]
lemma corr_error {m : ℝ} (hm : 0 < m) :
    |corr m - m⁻¹/8| ≤ (m⁻¹)^2 / 16 := by
  have a := powerLap hm (by norm_num : (0:ℝ)<1)
  have b := powerLap hm (by norm_num : (0:ℝ)<2)
  have i := (corrLap hm).1.int.sub (a.int.div_const 8)
  have z : (∫ s, |tilt m L s - tilt m (power 1) s/8|) ≤ ∫ s, tilt m (power 2) s/16 := by
    apply integral_mono i.abs (b.int.div_const 16)
    intro s
    change |tilt m L s - tilt m (power 1) s / 8| ≤ tilt m (power 2) s /16
    unfold tilt
    rw [mul_div_assoc,←mul_sub,abs_mul,abs_of_pos (exp_pos _),mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (L_error s) (exp_pos _).le
  have v := (abs_integral_le_integral_abs (f:=fun s => tilt m L s - tilt m (power 1) s/8)).trans z
  rw [integral_sub (corrLap hm).1.int (a.int.div_const 8),integral_div,integral_div,a.val,b.val,
    rpow_neg hm.le,rpow_neg hm.le,rpow_one,Real.rpow_two] at v
  rw [inv_pow]
  exact v
#print axioms corr_error
end Signed
