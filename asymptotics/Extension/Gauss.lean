import Extension.Equations
open Real Filter Topology MeasureTheory Set
noncomputable section
namespace Signed
lemma normalLimit {a : ℕ → ℝ} {y : ℝ} {n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (ha : Tendsto a atTop (𝓝 y)) :
    Tendsto (fun k => (1-a k/(n k:ℝ))^(n k)) atTop (𝓝 (exp (-y))) := by
  have u : Tendsto (fun k => (n k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have v := (ha.div_atTop u).const_sub 1
  rw [sub_zero] at v
  have h : Tendsto (fun k => (n k:ℝ)*log (1-a k/(n k:ℝ))) atTop (𝓝 (-y)) := by
    have b := ha.neg.div v (by norm_num)
    rw [div_one] at b
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' b ha.neg
    · filter_upwards [u.eventually (eventually_gt_atTop 0),v.eventually (lt_mem_nhds zero_lt_one)] with k p q
      apply le_trans _ (mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos q) p.le)
      have eq (v : ℝ) (h : v ≠ 0) : (n k:ℝ)*(1-v⁻¹) = ((n k:ℝ)*(v-1))/v := by field_simp
      rw [eq _ q.ne']
      have aux : (n k:ℝ)*((1-a k/(n k:ℝ))-1) = -a k := by field_simp;ring
      rw [aux]
      exact le_rfl
    · filter_upwards [u.eventually (eventually_gt_atTop 0),v.eventually (lt_mem_nhds zero_lt_one)] with k p q
      apply le_trans (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos q) p.le)
      exact le_of_eq (by field_simp;ring)
  apply h.rexp.congr'
  filter_upwards [v.eventually (lt_mem_nhds zero_lt_one)] with k p
  rw [Real.exp_nat_mul,Real.exp_log p]

def gauss (y : ℝ) := ∫ x in (0:ℝ)..1, exp (-(y*x)^2)
lemma integratedLimit {a : ℕ → ℝ} {y : ℝ} {n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (ha : Tendsto a atTop (𝓝 y)) :
    Tendsto (fun k => ∫ x in (0:ℝ)..1, (1-(a k*x)^2/(n k:ℝ))^(n k-1)) atTop (𝓝 (gauss y)) := by
  have u : Tendsto (fun k => (n k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
  · exact Eventually.of_forall fun k => Continuous.aestronglyMeasurable (by fun_prop)
  · filter_upwards [((ha.pow 2).div_atTop u).eventually (gt_mem_nhds zero_lt_one)] with k h
    filter_upwards with x hx
    rw [uIoc_of_le zero_le_one] at hx
    have x2 : x^2 ≤ 1 := by nlinarith [hx.1,hx.2]
    have e := div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg (a k)) x2) (Nat.cast_nonneg (α:=ℝ) (n k))
    have b : 0 ≤ 1-(a k*x)^2/(n k:ℝ) := by rw [mul_pow];linarith
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg b _)]
    exact pow_le_one₀ b (sub_le_self _ (by positivity))
  · exact intervalIntegrable_const
  · filter_upwards with x _
    have p := (ha.mul_const x).pow 2
    have b := (p.div_atTop u).const_sub 1
    rw [sub_zero] at b
    have t := (normalLimit hn p).div b (by norm_num)
    rw [div_one] at t
    apply t.congr'
    filter_upwards [b.eventually (lt_mem_nhds zero_lt_one),hn.eventually (eventually_gt_atTop 0)] with k h v
    rw [pow_sub₀ _ (ne_of_gt h) v,pow_one,div_eq_mul_inv]
    rfl
#print axioms integratedLimit
end Signed
