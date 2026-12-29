import Extension.Horner
namespace Signed
set_option maxHeartbeats 1000000
lemma lowerBound {a : ℕ → ℝ} {bs : List ℤ} {l r : ℤ} {w : ℝ} {mode : ℕ}
    (fit : Fits a bs) (len : bs.length = 353)
    (v : 10^40 ≤ lower mode l r 0 bs)
    (p : 0 ≤ w) (h : (l:ℝ) ≤ D*w) (k : (D:ℝ)*w ≤ r) :
    1/10^25 ≤ ∑ j ∈ Finset.range 353, (weight mode j:ℝ)*a j*w^j := by
  have q := horner (a:=a) mode h k p bs 0 (by simpa only [Nat.zero_add] using fit)
  simp only [Nat.zero_add,len] at q
  have z : (10:ℝ)^40 ≤ (lower mode l r 0 bs:ℝ) := by exact_mod_cast v
  apply le_of_mul_le_mul_left _ (show 0 < (S:ℝ) by norm_num [S])
  exact le_trans (by norm_num [S]) (z.trans q)
lemma valPos {a : ℕ → ℝ} {bs : List ℤ} {l r : ℤ} {w : ℝ}
    (fit : Fits a bs) (len : bs.length = 353) (v : 10^40 ≤ lower 0 l r 0 bs)
    (p : 0 ≤ w) (h : (l:ℝ) ≤ D*w) (k : (D:ℝ)*w ≤ r) :
    tail0/(1-3/5) < truncH a w := by
  apply lt_of_lt_of_le (show tail0/(1-3/5) < 1/10^25 by norm_num [tail0])
  simpa [weight,truncH] using lowerBound fit len v p h k
lemma valNeg {a : ℕ → ℝ} {bs : List ℤ} {l r : ℤ} {w : ℝ}
    (fit : Fits a bs) (len : bs.length = 353) (v : 10^40 ≤ lower 1 l r 0 bs)
    (p : 0 ≤ w) (h : (l:ℝ) ≤ D*w) (k : (D:ℝ)*w ≤ r) :
    truncH a w < -(tail0/(1-3/5)) := by
  have u := lowerBound fit len v p h k
  simp only [weight,show ¬(1:ℕ)=0 by decide,if_false,if_true,Int.cast_neg,Int.cast_one,neg_one_mul,one_mul,neg_mul,Finset.sum_neg_distrib] at u
  unfold truncH
  linarith [show tail0/(1-3/5) < 1/10^25 by norm_num [tail0]]
lemma derNeg {a : ℕ → ℝ} {bs : List ℤ} {l r : ℤ} {w : ℝ}
    (fit : Fits a bs) (len : bs.length = 353) (v : 10^40 ≤ lower 2 l r 0 bs)
    (p : 0 < w) (b : w ≤ 6/5) (h : (l:ℝ) ≤ D*w) (k : (D:ℝ)*w ≤ r) :
    truncD a w < -(tail1/(1-ratio1)) := by
  have u := lowerBound fit len v p.le h k
  have e : (∑ j ∈ Finset.range 353, (weight 2 j:ℝ)*a j*w^j) = -(truncD a w * w) := by
    rw [truncD,Finset.sum_mul,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    cases j with
    | zero => simp [weight]
    | succ j => simp [weight,pow_succ];ring
  rw [e] at u
  apply lt_of_mul_lt_mul_right _ p.le
  have t : tail1/(1-ratio1)*w < 1/10^25 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left b (by norm_num [tail1,tail0,ratio1] : 0 ≤ tail1/(1-ratio1)))
    norm_num [tail1,tail0,ratio1]
  linarith
#print axioms derNeg
end Signed
