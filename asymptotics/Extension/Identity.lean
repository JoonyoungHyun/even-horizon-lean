import Extension.Mass
import Extension.Delta
open Real Filter Topology
noncomputable section
namespace Signed
def invariant (n : ℕ) := (n:ℝ)*beta n^2*exp (2*corr n)
lemma invariant_step {n : ℕ} (hn : 0 < n) : invariant (n+1) = invariant n := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have e := congrArg exp (delta np)
  rw [mul_sub,exp_sub,exp_sub,exp_log (by positivity),exp_log (by positivity)] at e
  have q := (div_eq_iff (exp_pos _).ne').mp e
  unfold invariant
  rw [beta_step]
  push_cast
  rw [q]
  field_simp
  ring
theorem invariant_val {n : ℕ} (hn : 0 < n) : invariant n = 1/π := by
  have z := wallisLimit.mul (vanishes.const_mul 2).rexp
  rw [mul_zero,exp_zero,mul_one] at z
  have v : Tendsto invariant atTop (𝓝 (invariant n)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with m hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => exact ih.trans (invariant_step (hn.trans_le hm)).symm
  exact tendsto_nhds_unique v z
theorem correction_identity {n : ℕ} (hn : 0 < n) :
    corr n = -log (√(π*n) * beta n) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have b := beta_pos n
  have e := invariant_val hn
  unfold invariant at e
  have w := (eq_div_iff pi_pos.ne').mp e
  have h : (√(π*n) * beta n * exp (corr n))^2 = 1 := by
    rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq (exp _),←exp_add,←two_mul]
    linarith only [w]
  have u : √(π*n) * beta n * exp (corr n) = 1 := by
    nlinarith only [h,show 0 < √(π*n) * beta n * exp (corr n) by positivity]
  have z := congrArg log u
  rw [log_mul (by positivity) (by positivity),log_exp,log_one] at z
  linarith
#print axioms correction_identity
end Signed
