import Extension.ErrorBound
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open Real MeasureTheory Filter Topology Finset Set
noncomputable section
namespace Signed
def numerator (x : ℝ) := (1-exp (-x/2))/(2*(1+exp (-x/2)))
lemma num_analytic : AnalyticAt ℝ numerator 0 := by
  have e : AnalyticAt ℝ (fun x : ℝ => exp (-x/2)) 0 :=
    (analyticAt_id.neg.div analyticAt_const (by norm_num : (2:ℝ) ≠ 0)).rexp'
  exact (analyticAt_const.sub e).div (analyticAt_const.mul (analyticAt_const.add e)) (by norm_num)
def poly (a : ℕ → ℝ) (n : ℕ) (x : ℝ) := ∑ i ∈ Finset.range n, x^i * a i
lemma farPoly (a : ℕ → ℝ) (n : ℕ) {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, ∀ x ≥ d, |L x - poly a n x| ≤ C*x^n := by
  refine ⟨(1 + ∑ i ∈ Finset.range n, d^i * |a i|)/d^n,?_⟩
  intro x h
  have px := hd.trans_le h
  have v : 1 ≤ x/d := (one_le_div hd).mpr h
  have l : |L x| ≤ 1*(x/d)^n := by
    have u := (L_bounds x).2
    simp [power,px] at u
    rw [abs_of_nonneg (L_bounds x).1,one_mul]
    exact (show L x ≤ 1 by linarith).trans (one_le_pow₀ v)
  have t : |poly a n x| ≤ (∑ i ∈ Finset.range n, d^i*|a i|)*(x/d)^n := by
    rw [poly,Finset.sum_mul]
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    apply Finset.sum_le_sum
    intro i hi
    rw [abs_mul,abs_of_pos (pow_pos px i)]
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ v (Finset.mem_range.mp hi).le) (by positivity))
    exact le_of_eq (by rw [div_pow];field_simp;ring)
  apply le_trans (abs_sub _ _)
  apply le_trans (add_le_add l t)
  rw [←add_mul,div_pow]
  exact le_of_eq (by ring)
lemma taylorL :
    ∃ a : ℕ → ℝ, ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x > 0, |L x - poly a n x| ≤ C*x^n := by
  obtain ⟨p,h⟩ := num_analytic
  refine ⟨fun i => p.coeff (i+1),?_⟩
  intro n
  obtain ⟨B,hB⟩ := Asymptotics.isBigO_iff.mp (h.isBigO_sub_partialSum_pow (n+1))
  obtain ⟨d,hd,hb⟩ := Metric.mem_nhds_iff.mp hB
  obtain ⟨C,hc⟩ := farPoly (fun i => p.coeff (i+1)) n hd
  refine ⟨max 0 (max B C),le_max_left _ _,?_⟩
  intro x hx
  rcases le_or_gt d x with l|l
  · exact (hc x l).trans (mul_le_mul_of_nonneg_right
      ((le_max_right B C).trans (le_max_right _ _)) (pow_pos hx _).le)
  apply le_trans _ (mul_le_mul_of_nonneg_right
    ((le_max_left B C).trans (le_max_right 0 _)) (pow_pos hx n).le)
  have q := hb (show x ∈ Metric.ball (0:ℝ) d by simpa [Real.dist_eq,abs_of_pos hx] using l)
  have z : p.coeff 0 = 0 := by
    have e := h.coeff_zero (fun _ => (1:ℝ))
    rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,one_pow,one_smul] at e
    simpa [numerator] using e
  have e : p.partialSum (n+1) x = x*poly (fun i => p.coeff (i+1)) n x := by
    rw [FormalMultilinearSeries.partialSum,Finset.sum_range_succ',poly,Finset.mul_sum]
    simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul,z,mul_zero,add_zero]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have u : numerator x = x * L x := by rw [numerator,L,if_pos hx];field_simp;ring
  simp only [Set.mem_setOf_eq,zero_add,e,u,←mul_sub,Real.norm_eq_abs,abs_mul,abs_of_pos hx,
    abs_of_pos (pow_pos hx (n+1))] at q
  rw [pow_succ] at q
  apply le_of_mul_le_mul_left _ hx
  linarith only [q]
#print axioms taylorL
end Signed
