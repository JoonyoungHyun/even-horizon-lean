import Extension.Interpolate
import Extension.Shoulder
open MeasureTheory Real Set Filter Topology Failure
noncomputable section
namespace Signed
variable {d m : ℕ} {f : ℝ → ℝ} {z u : ℝ}
lemma secantPoint (hd : 0 < d) (h : Crossing f z u)
    {x y k : ℝ} (xy : x < y) (yk : y ≤ k) (s : ℝ) :
    ((y-x)/W d z)*atom d m z (aux d z f) k s ≤ atom d m z f x s - atom d m z f y s := by
  have e := secant xy yk (wp hd s) (wp hd z)
  unfold atom aux
  rcases le_or_gt 0 (f s) with a|a
  · rw [max_eq_right a]
    linarith only [mul_le_mul_of_nonneg_left e (mul_nonneg (pow_pos (xp s) m).le a)]
  rw [max_eq_left a.le,mul_zero,mul_zero,zero_mul,mul_zero,sub_nonneg]
  have t : z < s := by
    by_contra! l
    by_cases p : 0 < s
    · rcases l.eq_or_lt with rfl|l
      · exact not_lt_of_ge h.root.ge a
      · exact not_lt_of_ge (h.first s ⟨p,l⟩).le a
    · exact not_lt_of_ge (h.zero s (le_of_not_gt p)).ge a
  exact mul_le_mul_of_nonpos_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right xy.le
    (log_nonneg ((one_le_div (wp hd z)).mpr (wm hd h.pos t).le))))
    (mul_nonpos_of_nonneg_of_nonpos (pow_pos (xp s) m).le a.le)
lemma anti (hd : 0 < d) (h : Crossing f z u) (i : Integrable (fun s => X s^m*f s))
    {k : ℝ} (kp : 0 ≤ k) (pos : 0 < interp d m z (aux d z f) k) :
    StrictAntiOn (interp d m z f) (Icc 0 k) := by
  intro x hx y hy l
  have v := integral_mono ((atomInt hd (auxInt hd z i) z kp).const_mul ((y-x)/W d z))
    ((atomInt hd i z hx.1).sub (atomInt hd i z hy.1)) (secantPoint hd h l hy.2)
  rw [integral_const_mul] at v
  simp only [Pi.sub_apply] at v
  rw [integral_sub (atomInt hd i z hx.1) (atomInt hd i z hy.1)] at v
  exact sub_pos.mp ((mul_pos (div_pos (sub_pos.mpr l) (wp hd z)) pos).trans_le v)
#print axioms anti
end Signed
