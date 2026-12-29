import Extension.Limit
open Real Finset
noncomputable section
namespace Signed
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000
lemma bracket {a b w l u : ℝ} (ha : 0 ≤ a) (h : a ≤ w) (h' : w ≤ b)
    (hb : b^2/2 ≤ 1)
    (lo : 0 ≤ (∑ i ∈ Finset.range 20, (a^2/2)^i / i.factorial) - (a^2/2)^20*(21/((20:ℕ).factorial*20:ℝ)))
    (low : l < ((∑ i ∈ Finset.range 20, (a^2/2)^i / i.factorial) - (a^2/2)^20*(21/((20:ℕ).factorial*20:ℝ)))^2-1)
    (up : ((∑ i ∈ Finset.range 20, (b^2/2)^i / i.factorial) + (b^2/2)^20*(21/((20:ℕ).factorial*20:ℝ)))^2-1 < u) :
    l < exp (w^2)-1 ∧ exp (w^2)-1 < u := by
  have lab := h.trans h'
  have aa : 0 ≤ a^2/2 := by positivity
  have bb : 0 ≤ b^2/2 := by positivity
  have x := Real.exp_bound (x:=a^2/2) (by rw [abs_of_nonneg aa];nlinarith) (by decide : 0 < 20)
  have y := Real.exp_bound (x:=b^2/2) (by rw [abs_of_nonneg bb];exact hb) (by decide : 0 < 20)
  rw [abs_le,abs_of_nonneg aa] at x
  rw [abs_le,abs_of_nonneg bb] at y
  have v := exp_le_exp.mpr (show a^2/2 ≤ w^2/2 by nlinarith)
  have r := exp_le_exp.mpr (show w^2/2 ≤ b^2/2 by nlinarith)
  rw [show exp (w^2) = exp (w^2/2)^2 by rw [sq (exp _),←exp_add];ring_nf]
  push_cast at x y
  exact ⟨low.trans_le (sub_le_sub_right (pow_le_pow_left₀ lo (by linarith only [x,v]) 2) _),
    lt_of_le_of_lt (sub_le_sub_right (pow_le_pow_left₀ (exp_pos _).le (by linarith only [y,r]) 2) _) up⟩
theorem oddRate {w : ℝ} (h : 0.715911475785501279 ≤ w) (h' : w ≤ 0.715911475785501280) :
    0.6695084489598688 < exp (w^2)-1 ∧ exp (w^2)-1 < 0.6695084489598690 := by
  apply bracket (by norm_num) h h' <;> norm_num [Finset.sum_range_succ,Nat.factorial]
#print axioms oddRate
theorem evenRate {w : ℝ} (h : 1.163688984814661234 ≤ w) (h' : w ≤ 1.163688984814661235) :
    2.8735525338832874 < exp (w^2)-1 ∧ exp (w^2)-1 < 2.8735525338832877 := by
  apply bracket (by norm_num) h h' <;> norm_num [Finset.sum_range_succ,Nat.factorial]
#print axioms evenRate
end Signed
