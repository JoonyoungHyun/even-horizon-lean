import EvenProof.Walk
namespace EvenProof
noncomputable section
variable {m : ℕ} {p : ℝ}
lemma jumpPos (x : ℝ) (hm : 50 ≤ x) (lo : 0.49 ≤ p) (hi : p ≤ 0.5) : 0 < J x p := by
  have a : 0.24 ≤ p^2 := by nlinarith
  have b : p^2 ≤ 0.25 := by nlinarith
  have e : 0.11 ≤ p^3 := by nlinarith [mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ p)]
  have f : p^3 ≤ 0.125 := by nlinarith [mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ p)]
  have g : 0.8 ≤ 8*p^3-10*p^2+p+2 := by linarith
  have h : -2 ≤ -12*p^3+30*p^2-15*p := by linarith
  apply div_pos
  · unfold jump
    nlinarith only [mul_le_mul_of_nonneg_left g (sq_nonneg x),
      mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ x),lo,b,e,hm,
      mul_nonneg (sub_nonneg.mpr hm) (by linarith : 0 ≤ x)]
  · unfold H
    have : 0 < p := by linarith
    have : 0 < 1-p := by linarith
    have : 0 < 2*x-1 := by linarith
    positivity

lemma prepare (hm : 50 ≤ m) (hp : cutoff (2*m) ≤ p) (hi : p ≤ 0.5) :
    Window m p (forced (pay p) p m) (B (pay p) p) := by
  apply bellmanWindow hm
  intro j a b
  rcases b.eq_or_lt with rfl|lt
  · rcases hp.eq_or_lt with rfl|h
    · exact (sub_eq_zero.mp (root (by omega : 4 ≤ 2*j)).2.2).symm.le
    · exact le_of_not_ge fun e => not_le_of_gt h ((threshold
        ((root (by omega : 4 ≤ 2*j)).1.trans h) (by linarith) (by omega)).mp e)
  · have h := ((record m hm).2 j a lt).trans_le hp
    exact le_of_not_ge fun e => not_le_of_gt h ((threshold
      ((root (by omega : 4 ≤ 2*j)).1.trans h) (by linarith) (by omega)).mp e)

theorem localized (hm : 50 ≤ m) (eq : p = cutoff (2*m)) :
    (∀ j, 2 ≤ j → j ≤ m-9 → B (pay p) p j ≤ 0) ∧
    (∀ n, 3 ≤ n → n ≤ 2*m-16 → ∀ i, Y (pay p) p n i = 0) := by
  have lo := (record m hm).1.trans eq.ge
  have hi : p ≤ 0.5 := by linarith [(root (by omega : 4 ≤ 2*m)).2.1]
  have w := prepare hm eq.ge hi
  have g := gainBounds hm lo hi (identities lo hi)
  have tie : pay p (2*m) = W (pay p) p (2*m) := by
    rw [eq];exact (sub_eq_zero.mp (root (by omega : 4 ≤ 2*m)).2.2).symm
  have t : forced (pay p) p m (2*m) 1 = A (pay p) p m := by
    rw [w.even m (by omega) (by omega)]
    rw [show forced (pay p) p m (2*m-1) = Y (pay p) p (2*m-1) by
      funext i; simp [forced,show 2*m-1≠2*m+2 by omega]]
    rw [wait_premium _ (by omega),A,tie]
    rfl
  have h := localize hm lo hi w g t
  have hb := fun j a b => (g.early j a b).trans (max_le le_rfl h)
  refine ⟨hb,?_⟩
  intro n a b i
  simpa only [forced,if_neg (show n ≠ 2*m+2 by omega)] using zeroTail w hb n a b i
#print axioms localized
end
end EvenProof
