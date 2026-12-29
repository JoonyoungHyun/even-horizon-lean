import Extension.SmallRate
open Real Filter Topology EvenProof
noncomputable section
namespace Signed
def remR (p v : ℝ) := -bias p/(2*(1-p)*(2-v)) + 6*(1-p)/(1+2*v)
   - (4*p^3-11*p^2+11*p-3)/(p*(1-p)*(1+v))
def alpha (p : ℝ) := (1+2*(1-p))/(1-p)^2
def deltaB (p : ℝ) := 4/p^2
lemma coeffA {p : ℝ} (h : p < 1/2) : 4-da p = bias p*alpha p := by
  have : 0 < 1-p := by linarith
  unfold da alpha bias
  field_simp
  ring
lemma coeffB {p : ℝ} (h : 0 < p) : db p-5 = bias p*deltaB p := by
  unfold db deltaB bias
  field_simp
  ring
lemma B_rate {e : ℕ} (he : e ≤ 1) :
    Tendsto (fun m : ℕ => √(m:ℝ)*(B (pay (prob e m)) (prob e m) m / mass (prob e m) m)) atTop (𝓝 0) := by
  apply smallRate (B:=2)
  filter_upwards [short_bound,eventually_ge_atTop 50] with m b hm
  have p : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  interval_cases e
  · change |shortB m / mass (pe m) m| ≤ _
    rw [mass,abs_div,abs_mul,abs_of_pos (by positivity : 0 < (m:ℝ)+1),mul_comm ((m:ℝ)+1),←div_div]
    rw [←abs_div]
    exact div_le_div₀ (by norm_num) b p (by linarith)
  · rw [prob,(oddExact hm).2,zero_div,abs_zero];positivity
lemma rem_rate {e : ℕ} (he : e ≤ 1) :
    Tendsto (fun m : ℕ => √(m:ℝ)*(R (prob e m) m - (db (prob e m)-da (prob e m))/2))
      atTop (𝓝 0) := by
  have c : ContinuousAt (fun v : ℝ × ℝ => remR v.1 v.2) (1/2,0) := by
    unfold remR bias;fun_prop (disch:=norm_num)
  have b := c.tendsto.comp ((p_lim he).prodMk_nhds (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop)
  have z := (B_rate he).sub (t_lim.mul b)
  rw [zero_mul,sub_zero] at z
  apply z.congr'
  filter_upwards [eventually_ge_atTop 50] with m hm
  obtain ⟨l,h⟩ := p_bounds he hm
  have mp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  simp only [Function.comp_def,Pi.inv_apply]
  rw [(gains l (by linarith) m (by omega)).2,add_div,mul_div_cancel_left₀ _ (mass_pos l h m).ne',
    ←regular_eq _ _ mp,R]
  have a : t m = √(m:ℝ)*(m:ℝ)⁻¹ := by
    rw [t,rpow_neg mp.le,←sqrt_eq_rpow]
    field_simp
  rw [a]
  unfold regular remR
  simp only [div_eq_mul_inv]
  ring
#print axioms rem_rate
end Signed
