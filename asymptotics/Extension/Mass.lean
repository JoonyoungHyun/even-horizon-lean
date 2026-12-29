import Extension.Wallis
import Extension.Kernels
open MeasureTheory Real Real.Wallis Set Filter Topology
noncomputable section
namespace Signed
def beta (n : ℕ) : ℝ := n.centralBinom / (4:ℝ)^n
lemma beta_pos (n : ℕ) : 0 < beta n := by
  have h := Nat.centralBinom_pos n
  unfold beta
  positivity
lemma beta_step (n : ℕ) : beta (n+1) = beta n * (((n:ℝ)+1/2)/(n+1)) := by
  have h : ((n:ℝ)+1)*(↑(n+1).centralBinom:ℝ) = 2*(2*(n:ℝ)+1)*n.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold beta
  rw [pow_succ]
  field_simp
  linear_combination 2*(4:ℝ)^n*h
lemma wallisMass (n : ℕ) : W n * (2*(n:ℝ)+1) * beta n ^ 2 = 1 := by
  induction n with
  | zero => norm_num [W,beta]
  | succ n ih =>
    rw [W_succ,beta_step]
    push_cast
    calc
      _ = W n * (2*(n:ℝ)+1) * beta n ^ 2 := by field_simp;ring
      _ = 1 := ih
lemma wallisLimit : Tendsto (fun n : ℕ => (n:ℝ)*beta n ^ 2) atTop (𝓝 (1/π)) := by
  have i := (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
  have t := tendsto_W_nhds_pi_div_two.mul (i.const_add 2)
  have u := t.inv₀ (by positivity)
  rw [show ((π/2)*(2+0))⁻¹ = 1/π by field_simp] at u
  apply u.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have w := W_pos n
  field_simp
  linear_combination -(n:ℝ)*wallisMass n
#print axioms wallisLimit
end Signed
