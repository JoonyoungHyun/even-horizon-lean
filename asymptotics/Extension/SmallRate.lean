import Extension.Approx
import Extension.AllOrders
open Real Filter Topology
noncomputable section
namespace Signed
lemma smallRate {f : ℕ → ℝ} {B : ℝ}
    (h : ∀ᶠ m : ℕ in atTop, |f m| ≤ B/m) :
    Tendsto (fun m : ℕ => √(m:ℝ)*f m) atTop (𝓝 0) := by
  have v := t_lim.const_mul B
  rw [mul_zero] at v
  have q := v.neg
  rw [neg_zero] at q
  have b : ∀ᶠ m : ℕ in atTop, |√(m:ℝ)*f m| ≤ B*t m := by
    filter_upwards [h,eventually_gt_atTop 0] with m hm l
    have mp : (0:ℝ) < m := by exact_mod_cast l
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    apply le_trans (mul_le_mul_of_nonneg_left hm (sqrt_nonneg _))
    rw [t,rpow_neg mp.le,←sqrt_eq_rpow]
    exact le_of_eq (by field_simp;linear_combination B*sq_sqrt mp.le)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' q v
    (b.mono fun _ l => (abs_le.mp l).1) (b.mono fun _ l => (abs_le.mp l).2)
lemma U_rate : Tendsto (fun m : ℕ => √(m:ℝ)*(U m-u)) atTop (𝓝 0) := by
  apply smallRate (B:=1)
  filter_upwards [eventually_gt_atTop 0] with m h
  have mp : 0 < (m:ℝ) := by exact_mod_cast h
  have b := beta_pos m
  have a : U m = u*exp (-corr m) := by
    rw [correction_identity h,neg_neg,exp_log (by positivity),u,sqrt_div (by norm_num),sqrt_one,
      sqrt_mul pi_pos.le,U]
    field_simp
    ring
  obtain ⟨lo,hi⟩ := (corrLap mp).2
  have l := mul_le_mul_of_nonneg_left (add_one_le_exp (-corr m)) upos.le
  have v := mul_le_mul_of_nonneg_right ult.le lo
  have j := mul_le_of_le_one_right upos.le (exp_le_one_iff.mpr (neg_nonpos.mpr lo))
  have k := hi.trans (one_div_le_one_div_of_le mp (by linarith : (m:ℝ) ≤ 4*m))
  rw [a,abs_le]
  constructor <;> linarith [one_div_pos.mpr mp]
def E (e m : ℕ) := (1-bias (prob e m)^2)^m
lemma E_rate {e : ℕ} (he : e ≤ 1) :
    Tendsto (fun m : ℕ => √(m:ℝ)*(E e m-exp (-(y e m)^2))) atTop (𝓝 0) := by
  apply smallRate (B:=1)
  filter_upwards [compact he,eventually_gt_atTop 0] with m h hm
  have z := (approx_pow (sq_nonneg (y e m)) (pow_le_one₀ h.1 h.2) hm).1
  have q := y_sq e hm 1
  simp only [mul_one,one_mul] at q
  rw [q] at z
  exact z
lemma app_rate {e : ℕ} (he : e ≤ 1) :
    Tendsto (fun m : ℕ => √(m:ℝ)*(app m (y e m)-gauss (y e m))) atTop (𝓝 0) := by
  apply smallRate (B:=2)
  filter_upwards [compact he,eventually_gt_atTop 0] with m h hm
  exact approx_int hm h
#print axioms U_rate
end Signed
