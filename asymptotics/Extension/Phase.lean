import Extension.Kernels
open MeasureTheory Real Set Filter Topology Failure
noncomputable section
namespace Signed
def X (s : ℝ) := if 0 < s then exp (-s) else exp (-1)
def slope (d : ℕ) (s : ℝ) := (exp (d*s)-1)/d
def score (d : ℕ) (r s : ℝ) := phase (X s) (1-X s^d) r
lemma xp (s) : 0 < X s := by unfold X;split <;> positivity
lemma xu (s) : X s < 1 := by unfold X;split <;> rw [exp_lt_one_iff] <;> linarith
lemma xm : Measurable X := by
  unfold X
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
lemma xc {s} (hs : 0 < s) : ContinuousAt X s := by
  apply (show ContinuousAt (fun x : ℝ => exp (-x)) s by fun_prop).congr
  filter_upwards [lt_mem_nhds hs] with x hx
  simp [X,hx]
variable {d : ℕ} {s y : ℝ}
lemma xpow (hd : 0 < d) (s) : X s^d < 1 :=
  pow_lt_one₀ (xp s).le (xu s) hd.ne'
lemma xpform (d : ℕ) (hs : 0 < s) : X s ^ d = (exp (d*s))⁻¹ := by
  rw [X,if_pos hs,←exp_nat_mul,mul_neg,exp_neg]
lemma antix (hd : 0 < d) (hs : 0 < s) (h : s < y) : X y^d < X s^d := by
  rw [xpform d hs,xpform d (hs.trans h)]
  exact (inv_lt_inv₀ (exp_pos _) (exp_pos _)).mpr (exp_lt_exp.mpr
    (mul_lt_mul_of_pos_left h (by positivity)))
lemma slope_mono (hd : 0 < d) : StrictMono (slope d) := by
  intro x y h
  unfold slope
  exact div_lt_div_of_pos_right (sub_lt_sub_right (exp_lt_exp.mpr
    (mul_lt_mul_of_pos_left h (by positivity))) _) (by positivity)
lemma slope_pos (hd : 0 < d) (hs : 0 < s) : 0 < slope d s := by
  simpa [slope] using slope_mono hd hs
lemma critical (hd : 0 < d) (hs : 0 < s) :
    1-X s^d-slope d s*d*X s^d=0 := by
  rw [xpform d hs,slope]
  have dn : (d:ℝ) ≠ 0 := by positivity
  field_simp
lemma strict_peak (hd : 0 < d) (hs : 0 < s) (hy : 0 < y) (ne : y ≠ s) :
    score d (slope d s) y < score d (slope d s) s := by
  have dn : 0 < (d:ℝ) := by positivity
  have xx := pow_pos (xp y) d
  have yy := pow_pos (xp s) d
  have ww := sub_pos.mpr (xpow hd s)
  have diffp : X y^d ≠ X s^d := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact (antix hd hy h).ne'
    · exact (antix hd hs h).ne
  have t := log_lt_sub_one_of_pos (div_pos xx yy)
    (fun h => diffp ((div_eq_one_iff_eq yy.ne').mp h))
  rw [log_div xx.ne' yy.ne',log_pow,log_pow,show X y^d / X s^d - 1 = (X y^d-X s^d)/X s^d by rw [sub_div,div_self yy.ne']] at t
  have u := mul_le_mul_of_nonneg_left (tangent (sub_pos.mpr (xpow hd y)) ww) (slope_pos hd hs).le
  have e : (X y^d-X s^d)/X s^d + d*(slope d s*((1-X y^d-(1-X s^d))/(1-X s^d))) = 0 := by
    field_simp
    have v := critical hd hs
    linear_combination (X y^d-X s^d)*v
  unfold score phase
  apply lt_of_mul_lt_mul_left _ dn.le
  linarith [mul_le_mul_of_nonneg_left u dn.le]
#print axioms strict_peak
end Signed
