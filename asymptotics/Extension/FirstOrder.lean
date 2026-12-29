import Extension.Cluster
open Real Filter Topology MeasureTheory Set
noncomputable section
namespace Signed
lemma decreasing {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : gauss b ≤ gauss a := by
  apply intervalIntegral.integral_mono_on zero_le_one
    ((by fun_prop : Continuous (fun x : ℝ => exp (-(b*x)^2))).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun x : ℝ => exp (-(a*x)^2))).intervalIntegrable _ _)
  intro x hx
  apply exp_le_exp.mpr
  rw [mul_pow,mul_pow]
  exact neg_le_neg (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab _) (sq_nonneg _))
theorem eqStrict : StrictMonoOn equation (Icc 0 1) := by
  intro a ha b hb h
  have d := decreasing ha.1 h.le
  have e : gauss a ≤ 1 := by
    have q := decreasing le_rfl ha.1
    simpa [gauss] using q
  have l := mul_le_mul_of_nonneg_left d (sq_nonneg b)
  have s : a^2 < b^2 := by nlinarith [ha.1]
  have k := mul_le_mul_of_nonneg_right e (sub_nonneg.mpr s.le)
  have t : b^2*gauss b - a^2*gauss a ≤ 2*(b-a) := by
    nlinarith only [l,k,mul_nonneg (sub_nonneg.mpr h.le) (by linarith [ha.2,hb.2] : 0 ≤ 2-b-a)]
  have v := mul_le_mul_of_nonneg_left t upos.le
  have w := mul_le_mul_of_nonneg_right ult.le (sub_nonneg.mpr h.le)
  have j := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg s.le)) upos.le
  unfold equation probLimit
  linarith only [v,w,j,h]
lemma subseq {e : ℕ} (he : e ≤ 1) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    ∃ x ∈ Icc (0:ℝ) 1, equation x = 0 ∧
      ∃ φ : ℕ → ℕ, Tendsto (fun j => y e (n (φ j))) atTop (𝓝 x) := by
  obtain ⟨x,hx,φ,m,l⟩ := isCompact_Icc.tendsto_subseq' (x:=y e ∘ n) (hn.eventually (compact he)).frequently
  exact ⟨x,hx,cluster he (hn.comp m.tendsto_atTop) l,φ,l⟩
theorem scaledLimit :
    ∃ x ∈ Ioc (0:ℝ) 1, equation x = 0 ∧ ∀ e : ℕ, e ≤ 1 → Tendsto (y e) atTop (𝓝 x) := by
  obtain ⟨x,hx,eq,_⟩ := subseq (e:=0) (by decide) (n:=id) tendsto_id
  have p : 0 < x := by
    rcases hx.1.eq_or_lt with rfl|t
    · norm_num [equation] at eq
      linarith [upos]
    · exact t
  refine ⟨x,⟨p,hx.2⟩,eq,?_⟩
  intro e he
  apply tendsto_of_subseq_tendsto
  intro n hn
  obtain ⟨v,hv,q,φ,t⟩ := subseq he hn
  rw [eqStrict.injOn hx hv (eq.trans q.symm)]
  exact ⟨φ,t⟩
theorem firstOrder :
    ∃ x ∈ Ioc (0:ℝ) 1, equation x = 0 ∧ ∀ e : ℕ, e ≤ 1 →
      Tendsto (fun m : ℕ => √(↑(2*m+e) : ℝ) * Failure.deficit e m) atTop (𝓝 (x/√2)) := by
  obtain ⟨x,p,h,v⟩ := scaledLimit
  refine ⟨x,p,h,?_⟩
  intro e he
  have b := ((tendsto_const_nhds (x:=(e:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))).const_add 2
  have z := (b.sqrt.mul (v e he)).div_const 2
  rw [add_zero,show √2*x/2 = x/√2 by rw [div_eq_div_iff (by norm_num) (by positivity)];linear_combination x*sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at z
  apply z.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  unfold y bias prob Failure.deficit
  push_cast
  rw [←mul_assoc,←sqrt_mul (by positivity),show (2+(e:ℝ)/m)*m = 2*m+e by field_simp]
  ring
#print axioms firstOrder
end Signed
