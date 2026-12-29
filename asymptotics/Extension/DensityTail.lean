import Extension.Certificate
open Real Filter Topology
noncomputable section
namespace Signed
lemma geometricError {a : ℕ → ℝ} {s M q : ℝ} (h : HasSum a s)
    (u : 0 ≤ q) (v : q < 1) (b : ∀ n, |a n| ≤ M*q^n) :
    |s| ≤ M/(1-q) := by
  have t := (hasSum_geometric_of_lt_one u v).mul_left M
  rw [div_eq_mul_inv,abs_le]
  exact ⟨hasSum_le (fun n => (abs_le.mp (b n)).1) t.neg h,
    hasSum_le (fun n => (abs_le.mp (b n)).2) h t⟩
def tail0 : ℝ := 10^46*(3/5)^353
def ratio1 : ℝ := 3*354/(5*353)
def tail1 : ℝ := tail0*353/(6/5)
lemma densityTail {a : ℕ → ℝ} (b : ∀ n, |a n| ≤ 10^46/2^n)
    {w s : ℝ} (u : |w| ≤ 6/5)
    (h : HasSum (fun i : ℕ => a (353+i)*w^(353+i)) s) :
    |s| ≤ tail0/(1-3/5) := by
  apply geometricError h (by norm_num) (by norm_num)
  intro n
  rw [abs_mul,abs_pow]
  apply le_trans (mul_le_mul (b _) (pow_le_pow_left₀ (abs_nonneg w) u _) (by positivity) (by positivity))
  rw [div_mul_eq_mul_div,mul_div_assoc,←div_pow,pow_add]
  unfold tail0
  rw [show (6/5:ℝ)/2=3/5 by norm_num,mul_assoc]
lemma derivativeTail {a : ℕ → ℝ} (b : ∀ n, |a n| ≤ 10^46/2^n)
    {w s : ℝ} (u : |w| ≤ 6/5)
    (h : HasSum (fun i : ℕ => a (353+i)*((353:ℝ)+i)*w^(352+i)) s) :
    |s| ≤ tail1/(1-ratio1) := by
  have t (n : ℕ) : (353+(n:ℝ))*(3/5)^n ≤ 353*ratio1^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [pow_succ,pow_succ,←mul_assoc 353]
      apply le_trans _ (mul_le_mul_of_nonneg_right ih (by unfold ratio1;norm_num))
      unfold ratio1
      nlinarith [show 0 ≤ (n:ℝ)*(3/5)^n by positivity]
  apply geometricError h (by unfold ratio1;norm_num) (by unfold ratio1;norm_num)
  intro n
  rw [abs_mul,abs_mul,abs_pow,abs_of_nonneg (by positivity : 0 ≤ 353+(n:ℝ))]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right (b _) (by positivity))
    (pow_le_pow_left₀ (abs_nonneg w) u _) (by positivity) (by positivity))
  have k := mul_le_mul_of_nonneg_left (t n) (by unfold tail0;positivity : 0 ≤ tail0/(6/5))
  rw [pow_add,pow_add,show (3/5:ℝ)^n=(6/5)^n/2^n by rw [←div_pow];norm_num] at *
  unfold tail1 tail0 at *
  convert k using 1 <;> ring
#print axioms densityTail
#print axioms derivativeTail
end Signed
