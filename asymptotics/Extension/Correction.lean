import Extension.Laplace
open MeasureTheory Real Set
noncomputable section
namespace Signed
def L (s : ℝ) := if 0 < s then (1-exp (-s/2))/(2*s*(1+exp (-s/2))) else 0
def corr (m : ℝ) := ∫ s, tilt m L s
lemma L_bounds (s : ℝ) : 0 ≤ L s ∧ L s ≤ power 1 s / 4 := by
  by_cases h : 0 < s
  · have p := exp_pos (-s/2)
    simp only [L,if_pos h,power,indicator_of_mem (mem_Ioi.mpr h),sub_self,rpow_zero,
      Gamma_one,div_one]
    constructor
    · exact div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))) (by positivity)
    · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [add_one_le_exp (-s/2)]
  · simp [L,h,power]
lemma corrLap {m : ℝ} (h : 0 < m) :
    Lap m L (corr m) ∧ 0 ≤ corr m ∧ corr m ≤ 1/(4*m) := by
  have a := powerLap h (by norm_num : (0:ℝ) < 1)
  have lo (s) : 0 ≤ tilt m L s := mul_nonneg (exp_pos _).le (L_bounds s).1
  have hi (s) : tilt m L s ≤ tilt m (power 1) s / 4 := by
    unfold tilt
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (L_bounds s).2 (exp_pos _).le
  have b := a.int.div_const 4
  have me : Measurable L := by
    unfold L
    exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const
  have i : Integrable (tilt m L) := by
    apply b.mono' (by unfold tilt;exact (by fun_prop : Measurable (fun s => exp (-m*s)*L s)).aestronglyMeasurable)
    filter_upwards with s
    rw [Real.norm_eq_abs,abs_of_nonneg (lo s)]
    exact hi s
  refine ⟨⟨fun s => (L_bounds s).1,fun s hs => by simp [L,not_lt.mpr hs],i,rfl⟩,integral_nonneg lo,?_⟩
  have z := integral_mono i b hi
  rw [integral_div,a.val,rpow_neg h.le,rpow_one] at z
  unfold corr
  exact z.trans_eq (by field_simp;ring)
def t (m : ℝ) := m ^ (-(1/2:ℝ))
lemma range {m : ℝ} (hm : 25 < m) :
    0 < t m ∧ t m < 1/5 ∧ 0 ≤ corr m ∧ corr m < 7/200 := by
  have p : 0 < m := by linarith
  obtain ⟨_,a,b⟩ := corrLap p
  unfold t
  rw [rpow_neg p.le,←sqrt_eq_rpow]
  refine ⟨by positivity,?_,a,b.trans_lt ?_⟩
  · rw [←one_div,div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_sqrt p.le,sqrt_nonneg m]
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
#print axioms corrLap
#print axioms range
end Signed
