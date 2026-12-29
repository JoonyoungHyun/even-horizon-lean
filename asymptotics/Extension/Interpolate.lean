import Extension.Secant
open MeasureTheory Real Set Filter Topology Failure
noncomputable section
namespace Signed
def atom (d m : ℕ) (z : ℝ) (f : ℝ → ℝ) (k s : ℝ) :=
  X s^m*f s * exp (k*log (W d s/W d z))
def interp (d m : ℕ) (z : ℝ) (f : ℝ → ℝ) (k : ℝ) := ∫ s, atom d m z f k s
variable {d m : ℕ} {f : ℝ → ℝ} {z u : ℝ}
lemma atomBound (hd : 0 < d) {k b : ℝ} (hk : 0 ≤ k) (hb : k ≤ b) (s : ℝ) :
    ‖atom d m z f k s‖ ≤ |X s^m*f s| * exp (b*log (1/W d z)) := by
  rw [atom,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have h := wp hd z
  have l := log_nonneg (one_le_div h |>.mpr (wu d z))
  exact exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (log_le_log (div_pos (wp hd s) h)
    (div_le_div_of_nonneg_right (wu d s) h.le)) hk).trans (mul_le_mul_of_nonneg_right hb l))
lemma atomMeas (i : Integrable (fun s => X s^m*f s)) (d : ℕ) (z k : ℝ) :
    AEStronglyMeasurable (atom d m z f k) volume := by
  have a : Measurable (fun s => exp (k*log (W d s/W d z))) := by
    have := xm;unfold W;fun_prop
  exact i.1.mul a.aestronglyMeasurable
lemma atomInt (hd : 0 < d) (i : Integrable (fun s => X s^m*f s)) (z : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    Integrable (atom d m z f k) :=
  (i.abs.mul_const (exp (k*log (1/W d z)))).mono' (atomMeas i d z k)
    (Eventually.of_forall (atomBound hd hk le_rfl))
lemma interpCont (hd : 0 < d) (i : Integrable (fun s => X s^m*f s)) (z b : ℝ) :
    ContinuousOn (interp d m z f) (Icc 0 b) := by
  intro k _
  apply tendsto_integral_filter_of_dominated_convergence
    (fun s => |X s^m*f s| * exp (b*log (1/W d z)))
  · exact Eventually.of_forall (atomMeas i d z)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact Eventually.of_forall (atomBound hd hx.1 hx.2)
  · exact i.abs.mul_const _
  · filter_upwards with s
    exact (show Continuous (fun k => atom d m z f k s) by unfold atom;fun_prop).continuousWithinAt
lemma interpNat (hd : 0 < d) (m k : ℕ) (z : ℝ) (f : ℝ → ℝ) :
    interp d m z f k = (∫ s, ker X (W d) f m k s) / W d z^k := by
  rw [interp,←integral_div]
  apply integral_congr_ae
  filter_upwards with s
  rw [atom,exp_nat_mul,exp_log (div_pos (wp hd s) (wp hd z)),div_pow,Failure.ker,mul_div_assoc]
#print axioms interpCont
end Signed
