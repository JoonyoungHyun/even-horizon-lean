import Extension.Laplace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open MeasureTheory Real Set
noncomputable section
namespace Signed
def diff (a b s : ℝ) := (exp (-a*s)-exp (-b*s))/s
lemma frullani {a b : ℝ} (ha : 0 < a) (h : a ≤ b) :
    IntegrableOn (diff a b) (Ioi 0) ∧ (∫ s in Ioi 0, diff a b s) = log (b/a) := by
  let f (x s : ℝ) := exp (-x*s)
  have e (x : ℝ) (hx : 0 < x) : (∫ s in Ioi 0, f x s) = x⁻¹ := by
    unfold f
    rw [integral_exp_mul_Ioi (by linarith : -x < 0)]
    simp
  have i : Integrable (Function.uncurry f)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioi 0))) := by
    apply (integrable_prod_iff (by apply Continuous.aestronglyMeasurable;unfold Function.uncurry f;fun_prop)).mpr
    constructor
    · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=a) (b:=b))] with x hx
      exact integrableOn_exp_mul_Ioi (by linarith [hx.1] : -x < 0) 0
    · have u : ContinuousOn (fun x : ℝ => x⁻¹) (Icc a b) :=
        continuousOn_id.inv₀ (fun x hx => (ha.trans_le hx.1).ne')
      apply (u.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun _ measurableSet_Ioc
      intro x hx
      simp only [Function.uncurry,Real.norm_eq_abs,abs_of_pos (exp_pos _),f]
      exact (e x (ha.trans hx.1)).symm
  have d (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) : (∫ x in Ioc a b, f x s) = diff a b s := by
    rw [←intervalIntegral.integral_of_le h]
    unfold f diff
    simp_rw [show ∀ x : ℝ, -x*s = x*(-s) by intro x;ring]
    have t := intervalIntegral.mul_integral_comp_mul_right (a:=a) (b:=b) (f:=exp) (c:=-s)
    rw [integral_exp] at t
    apply (eq_div_iff (ne_of_gt (mem_Ioi.mp hs))).mpr
    linarith
  refine ⟨i.integral_prod_right.congr (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs;exact d s hs),?_⟩
  rw [←setIntegral_congr_fun measurableSet_Ioi d,←integral_integral_swap i]
  calc
    _ = ∫ x in Ioc a b, x⁻¹ := setIntegral_congr_fun measurableSet_Ioc (fun x hx => e x (ha.trans hx.1))
    _ = _ := by rw [←intervalIntegral.integral_of_le h,integral_inv_of_pos ha (ha.trans_le h)]
#print axioms frullani
end Signed
