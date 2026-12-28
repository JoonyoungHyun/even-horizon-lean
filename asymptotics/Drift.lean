import Increments
open Filter Topology
namespace EvenProof
noncomputable section
variable {p r t : ℝ}
lemma drift (hp : 0 < p) (hq : p < 1) (hr : 0 < r) (hu : r ≤ 1)
    (hd : p+(1-p)*r^2 ≤ t*r) {v : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, v i ≤ c*r^i) (i : ℕ) : P p v i ≤ c*t*r^i := by
  have b := add_le_add (mul_le_mul_of_nonneg_left (h (i-1)) hp.le)
    (mul_le_mul_of_nonneg_left (h (i+1)) (sub_nonneg.mpr hq.le))
  apply le_trans b
  cases i with
  | zero =>
    norm_num
    apply le_of_mul_le_mul_right _ hr
    nlinarith only [mul_le_mul_of_nonneg_left hd hc,mul_le_mul_of_nonneg_left hu (mul_nonneg hp.le hc)]
  | succ i =>
    simp only [Nat.add_sub_cancel,pow_succ]
    linarith only [mul_le_mul_of_nonneg_left hd (mul_nonneg hc (pow_pos hr i).le)]

lemma payBounds (hp : 0 < p) (hq : p < 1) (hr : 0 < r)
    (hd : p+(1-p)*r^2 ≤ r) (n : ℕ) : 1-r^2 ≤ pay p n ∧ pay p n ≤ 1 := by
  rw [←survivalPay p hq]
  suffices ∀ i, 1-r^(i+1) ≤ S p n i ∧ S p n i ≤ 1 from this 1
  induction n with
  | zero => intro i;rw [S]; exact ⟨sub_le_self _ (by positivity),le_rfl⟩
  | succ n ih =>
    intro i
    have q := sub_nonneg.mpr hq.le
    cases i with
    | zero =>
      rw [S]
      constructor
      · norm_num
        have t := mul_le_mul_of_nonneg_left (ih 1).1 q
        norm_num at t
        linarith only [hd,t]
      · linarith only [hp,mul_le_mul_of_nonneg_left (ih 1).2 q]
    | succ i =>
      rw [S]
      constructor
      · have a := add_le_add (mul_le_mul_of_nonneg_left (ih i).1 hp.le)
          (mul_le_mul_of_nonneg_left (ih (i+2)).1 q)
        simp only [pow_succ] at a ⊢
        linarith only [a,mul_le_mul_of_nonneg_left hd (pow_pos hr (i+1)).le, pow_succ r i,
          mul_le_mul_of_nonneg_left hd (mul_nonneg (pow_pos hr i).le hr.le)]
      · linarith only [mul_le_mul_of_nonneg_left (ih i).2 hp.le,
          mul_le_mul_of_nonneg_left (ih (i+2)).2 q]

lemma decay (hp : 0 < p) (hq : p < 1) (hr : 1/2 ≤ r) (hu : r ≤ 1)
    (ht : 0 < t) (ht' : t ≤ 1) (hd : p+(1-p)*r^2 ≤ t*r)
    (n i : ℕ) : F (pay p) p n i ≤ 2*t^n*r^i := by
  have rp : 0 < r := by linarith
  have h := hd.trans (by nlinarith : t*r ≤ r)
  have valB (k j : ℕ) : V (pay p) p k j ≤ 2*r^j := by
    induction k generalizing j with
    | zero =>
      rw [V]
      split
      · interval_cases j <;> norm_num
        linarith
      · positivity
    | succ k ih =>
      have b := drift hp hq rp hu (t:=1) (by simpa using h) (by norm_num : (0:ℝ) ≤ 2) ih j
      rw [mul_one] at b
      rw [V]
      split
      · subst j
        exact max_le ((payBounds hp hq rp h _).2.trans (by rw [pow_one];linarith)) b
      · exact b
  induction n generalizing i with
  | zero => rw [F,pow_zero,mul_one];exact valB _ _
  | succ n ih =>
    rw [F,pow_succ,←mul_assoc]
    exact drift hp hq rp hu hd (by positivity) ih i
#print axioms decay
end
end EvenProof
