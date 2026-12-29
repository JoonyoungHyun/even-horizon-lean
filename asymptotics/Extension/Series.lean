import Main
import Mathlib.MeasureTheory.Integral.DominatedConvergence
noncomputable section
open MeasureTheory
namespace Signed
abbrev IJ := ℕ × ℕ
def Small (c : IJ → ℝ) := ∀ n : IJ, |c n| ≤ 0.26 * 5^n.1 * (200/7)^n.2
def term (t g : ℝ) (n : IJ) := t^(n.1+1) * g^n.2
lemma absolute {t g : ℝ} (ht : 0 ≤ t) (hu : t < 1/5) (hg : 0 ≤ g) (hv : g < 7/200)
    {c : IJ → ℝ} (h : Small c) : Summable (fun n => |c n| * term t g n) := by
  have a := summable_geometric_of_lt_one (by positivity : 0 ≤ 5*t) (by linarith)
  have b := summable_geometric_of_lt_one (by positivity : 0 ≤ 200/7*g) (by linarith)
  have s := (a.mul_of_nonneg b (fun n => by dsimp;positivity)
    (fun n => by dsimp;positivity)).mul_left (0.26*t)
  apply Summable.of_nonneg_of_le _ _ s
  · intro n; unfold term;positivity
  · intro n
    dsimp only
    apply le_trans (mul_le_mul_of_nonneg_right (h n) (by unfold term;positivity))
    unfold term
    rw [pow_succ,mul_pow,mul_pow]
    exact le_of_eq (by ring)

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
def density (c : IJ → ℝ) (K : IJ → α → ℝ) (s : α) := ∑' n, c n * K n s
theorem exchange {w : α → ℝ} {K : IJ → α → ℝ} {c : IJ → ℝ} {t g : ℝ}
    (ht : 0 ≤ t) (hu : t < 1/5) (hg : 0 ≤ g) (hv : g < 7/200)
    (hc : Small c) (pos : ∀ n s, 0 ≤ w s * K n s)
    (int : ∀ n, Integrable (fun s => w s * K n s) μ)
    (eval : ∀ n, (∫ s, w s * K n s ∂μ) = term t g n) :
    HasSum (fun n => c n * term t g n) (∫ s, w s * density c K s ∂μ) := by
  let F (n : IJ) (s : α) := c n * (w s * K n s)
  have h (n : IJ) : Integrable (F n) μ := (int n).const_mul _
  have q : Summable (fun n => ∫ s, ‖F n s‖ ∂μ) := by
    apply (absolute ht hu hg hv hc).congr
    intro n
    simp only [F,Real.norm_eq_abs,abs_mul (c n),abs_of_nonneg (pos n _),integral_const_mul,eval]
  have z := hasSum_integral_of_summable_integral_norm h q
  have e (s : α) : w s * density c K s = ∑' n, F n s := by
    unfold density
    rw [←tsum_mul_left]
    apply tsum_congr
    intro n
    exact mul_left_comm _ _ _
  simp_rw [e]
  simpa only [F,integral_const_mul,eval] using z
#print axioms absolute
#print axioms exchange
end Signed
