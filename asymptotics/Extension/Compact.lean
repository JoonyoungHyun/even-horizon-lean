import Extension.Normalize
open Filter Topology Real MeasureTheory Set
noncomputable section
namespace Signed
def y (e m : ℕ) := √(m:ℝ) * bias (prob e m)
def U (m : ℕ) := √(m:ℝ) * beta m
def u := √(1/π)
lemma upos : 0 < u := by unfold u;positivity
lemma ult : u < 1 := by
  unfold u
  have h : 1/π < 1 := by rw [div_lt_iff₀ pi_pos];have t := Wallis.W_le 1;norm_num [Wallis.W] at t;linarith
  nlinarith [sq_sqrt (by positivity : (0:ℝ) ≤ 1/π),sqrt_nonneg (1/π)]
lemma U_lim : Tendsto U atTop (𝓝 u) := by
  apply wallisLimit.sqrt.congr'
  filter_upwards with m
  rw [sqrt_mul (by positivity),sqrt_sq (beta_pos m).le]
  rfl
lemma majzero (m : ℕ) (h : 0 < m) : maj 0 m = 1 := by
  induction m,h using Nat.le_induction with
  | base => norm_num [maj,mass_closed,beta,bias]
  | succ m h ih => rw [maj,ih,mass_closed];simp [bias,show m ≠ 0 by omega]
lemma majbounds {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1/2) {m : ℕ} (hm : 0 < m) :
    0 ≤ maj p m ∧ maj p m ≤ 1 := by
  have a : 0 ≤ bias p := by unfold bias;linarith
  have b : bias p ≤ 1 := by unfold bias;linarith
  have d := beta_pos m
  have non (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ (1-x^2)^(m-1) :=
    pow_nonneg (by nlinarith [hx.1,hx.2]) _
  have j : 0 ≤ I (bias p) (m-1) := intervalIntegral.integral_nonneg a
    (fun x hx => non x ⟨hx.1,hx.2.trans b⟩)
  rw [majority,Vint]
  refine ⟨by positivity,?_⟩
  apply le_trans _ (majzero m hm).le
  rw [majority,Vint]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [show bias 0 = 1 by norm_num [bias]]
  apply intervalIntegral.integral_mono_interval le_rfl a b
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact non x ⟨hx.1.le,hx.2⟩
  · exact (show Continuous (fun x : ℝ => (1-x^2)^(m-1)) by fun_prop).intervalIntegrable _ _
def mix (p v : ℝ) := da p*v + db p*(1-v)
lemma scaledEq {e m : ℕ} (he : e ≤ 1) (hm : 50 ≤ m) :
    y e m * mix (prob e m) (maj (prob e m) m) =
      R (prob e m) m * U m * (1-bias (prob e m)^2)^m := by
  obtain ⟨l,h⟩ := p_bounds he hm
  have mp := mass_pos l h m
  have r := div_mul_cancel₀ (common (prob e m) (maj (prob e m) m)) mp.ne'
  change R (prob e m) m * mass (prob e m) m = _ at r
  rw [mass_closed] at r
  unfold y mix U
  unfold common at r
  linear_combination -√(m:ℝ) * r
theorem compact {e : ℕ} (he : e ≤ 1) : ∀ᶠ m in atTop, y e m ∈ Icc 0 1 := by
  filter_upwards [eventually_ge_atTop 50,U_lim.eventually (gt_mem_nhds ult),
    (R_lim he).eventually (gt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with m hm um rm
  obtain ⟨l,h⟩ := p_bounds he hm
  have p : 0 < prob e m := by linarith
  have q : 0 < 1-prob e m := by linarith
  have a : 1 ≤ da (prob e m) := by unfold da;rw [le_div_iff₀ (by positivity)];nlinarith
  have b : 1 ≤ db (prob e m) := by unfold db;field_simp;rw [le_div_iff₀ (by positivity)];nlinarith [sq_nonneg (1-prob e m)]
  obtain ⟨v,w⟩ := majbounds p.le h.le (by omega : 0 < m)
  have mn : 1 ≤ mix (prob e m) (maj (prob e m) m) := by
    unfold mix
    linarith [mul_le_mul_of_nonneg_right a v,mul_le_mul_of_nonneg_right b (sub_nonneg.mpr w)]
  have yn : 0 ≤ y e m := mul_nonneg (sqrt_nonneg _) (by unfold bias;linarith)
  have un : 0 ≤ U m := mul_nonneg (sqrt_nonneg _) (beta_pos m).le
  have bb : 0 ≤ 1-bias (prob e m)^2 := by unfold bias;nlinarith
  refine ⟨yn,?_⟩
  apply le_trans (le_mul_of_one_le_right yn mn)
  rw [scaledEq he hm]
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left un rm.le)
    (pow_nonneg bb m)).trans ((mul_le_of_le_one_right un
      (pow_le_one₀ bb (sub_le_self _ (sq_nonneg _)))).trans um.le)
#print axioms compact
end Signed
