import Extension.Leading
import Mathlib.Analysis.Calculus.DSlope
open Filter Real Topology MeasureTheory
noncomputable section
namespace Signed
lemma derivProb (x : ℝ) : HasDerivAt probLimit (u*exp (-x^2)) x := by
  let F (t : ℝ) := exp (-t^2)
  have c : Continuous F := by unfold F;fun_prop
  have e : probLimit = fun y => 1/2 + u*(∫ t in (0:ℝ)..y, F t) := by
    funext y
    have a := intervalIntegral.mul_integral_comp_mul_left (a:=0) (b:=1) (c:=y) (f:=F)
    rw [mul_zero,mul_one] at a
    rw [probLimit,←a,mul_assoc]
    rfl
  rw [e]
  have a := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 x)
    c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
  exact (a.const_mul u).const_add _
lemma derivEq (x : ℝ) : HasDerivAt equation (5-probLimit x) x := by
  have i := hasDerivAt_id' x
  have a := i.mul ((derivProb x).const_sub 5)
  have b := ((i.pow 2).neg.exp).const_mul (1/2*u)
  convert a.sub b using 1
  norm_num
  ring
lemma eqRate {v : ℕ → ℝ} {x L : ℝ} (hx : equation x = 0)
    (d : 5-probLimit x ≠ 0) (h : Tendsto v atTop (𝓝 x))
    (r : Tendsto (fun m : ℕ => √(m:ℝ)*equation (v m)) atTop (𝓝 L)) :
    Tendsto (fun m : ℕ => √(m:ℝ)*(v m-x)) atTop (𝓝 (L/(5-probLimit x))) := by
  have t := (continuousAt_dslope_same.mpr (derivEq x).differentiableAt).tendsto.comp h
  rw [dslope_same,(derivEq x).deriv] at t
  apply (r.div t d).congr'
  filter_upwards [t.eventually (isOpen_ne.mem_nhds d)] with n hn
  rw [Pi.div_apply,div_eq_iff hn]
  have e := sub_smul_dslope equation x (v n)
  rw [smul_eq_mul,hx,sub_zero] at e
  simp only [Function.comp_apply]
  rw [mul_assoc,e]
#print axioms eqRate
end Signed
