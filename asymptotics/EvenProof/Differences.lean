import EvenProof.Gradient
namespace EvenProof
noncomputable section
set_option maxHeartbeats 2000000
variable {p : ℝ}

lemma evenMix (p : ℝ) (j : ℕ) :
    mix p (2*j) 0 = p*(2*p-1)*C p j+(p^2-3*p+1)*C p (j+1)+C p (j+2) := by
  unfold mix
  rw [parity p (2*j+1) 0 (by omega), parity p (2*j+3) 0 (by omega),
      show 2*j+2 = 2*(j+1) by omega,show 2*j+4=2*(j+2) by omega,
      return_even,return_even,return_even];ring

lemma oddMix (p : ℝ) (j : ℕ) :
    mix p (2*j+1) 0 = (p-1)*(2*p-1)*C p (j+1)+(1-p)*C p (j+2) := by
  unfold mix
  rw [parity p (2*j+1) 0 (by omega), parity p (2*j+1+2) 0 (by omega),
      parity p (2*j+1+4) 0 (by omega),
      show 2*j+1+1=2*(j+1) by omega,show 2*j+1+3=2*(j+2) by omega,
      return_even,return_even];ring

def loss (p : ℝ) (j : ℕ) := mix p (2*j-2) 0 - p*mix p (2*j-3) 0
def other (p : ℝ) (j : ℕ) := mix p (2*j-1) 0 - p*mix p (2*j-2) 0
lemma loss_eq (p : ℝ) (j : ℕ) (h : 2 ≤ j) :
    loss p j = p*(2*p-1)*C p (j-1)+(p^2-3*p+1)*C p j + C p (j+1) -
      p*((p-1)*(2*p-1)*C p (j-1)+(1-p)*C p j) := by
  unfold loss
  rw [show 2*j-2=2*(j-1) by omega, show 2*j-3=2*(j-2)+1 by omega,
      evenMix,oddMix,show j-1+1=j by omega,show j-1+2=j+1 by omega,
      show j-2+1=j-1 by omega,show j-2+2=j by omega]
lemma other_eq (p : ℝ) (j : ℕ) (h : 2 ≤ j) :
    other p j = (p-1)*(2*p-1)*C p j+(1-p)*C p (j+1) -
    p*(p*(2*p-1)*C p (j-1)+(p^2-3*p+1)*C p j + C p (j+1)) := by
  unfold other
  rw [show 2*j-2=2*(j-1) by omega, show 2*j-1=2*(j-1)+1 by omega,
      evenMix,oddMix,show j-1+1=j by omega,show j-1+2=j+1 by omega]

lemma fall (lo : 0.49 ≤ p) (hi : p ≤ 0.5) (j : ℕ) (h : 2 ≤ j) :
    p*(B (pay p) p j - A (pay p) p j) = loss p j := by
  have r := stepF lo hi (2*j-3)
  rw [show 2*j-3+1=2*j-2 by omega] at r
  unfold A B pay loss
  rw [show (2*j+1)/2=j by omega,show (2*j)/2=j by omega,show 2*j+1-3=2*j-2 by omega]
  unfold base pay at r
  linarith only [r]

lemma cross (lo : 0.49 ≤ p) (hi : p ≤ 0.5) (j : ℕ) (h : 2 ≤ j) :
    p*(A (pay p) p (j+1) - B (pay p) p j) =
      other p j - p*(C p j*((4*j+2)/(j+2))*p^2) := by
  have r := stepF lo hi (2*j-2)
  rw [show 2*j-2+1=2*j-1 by omega] at r
  unfold A B pay other
  rw [show (2*j+1)/2=j by omega,show (2*(j+1))/2=j+1 by omega,
    show 2*j+1-3=2*j-2 by omega,show 2*(j+1)-3=2*j-1 by omega,u]
  unfold base pay at r
  linarith only [r]

lemma cprev (lo : 0.49 ≤ p) (hi : p ≤ 0.5) (j : ℕ) (h : 2 ≤ j) :
    C p (j-1) = C p j * (j+1) / ((4*j-2)*p*(1-p)) := by
  have hj : (2:ℝ) ≤ j := by exact_mod_cast h
  have r := csucc p (j-1)
  rw [Nat.sub_add_cancel (by omega),Nat.cast_sub (by omega),Nat.cast_one] at r
  rw [eq_div_iff (by exact ne_of_gt (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)))]
  linarith only [r]
lemma cnext (p : ℝ) (j : ℕ) :
    C p (j+1) = C p j * (4*j+2) * (p*(1-p)) / (j+2) := by
  rw [eq_div_iff (by positivity)];exact csucc p j

theorem formulas (lo : 0.49 ≤ p) (hi : p ≤ 0.5) (j : ℕ) (h : 2 ≤ j) :
    B (pay p) p j - A (pay p) p j = J j p*C p j ∧
    A (pay p) p (j+1) - A (pay p) p j = KA j p*C p j ∧
    B (pay p) p (j+1) - B (pay p) p j = KB j p*C p j := by
  have a := fall lo hi j h
  have b := cross lo hi j h
  have d := fall lo hi (j+1) (by omega)
  have hp : 0 < p := by linarith
  have hq : 0 < 1-p := by linarith
  have hj : (2:ℝ) ≤ j := by exact_mod_cast h
  have h1 : 0 < 2*(j:ℝ)-1 := by linarith
  have h2 : 0 < 4*(j:ℝ)-2 := by linarith
  refine ⟨?_,?_,?_⟩
  · apply mul_left_cancel₀ hp.ne'
    rw [a,loss_eq _ _ h,cprev lo hi _ h,cnext p j]
    unfold J jump H
    field_simp
    ring
  · apply mul_left_cancel₀ hp.ne'
    rw [show p*(A (pay p) p (j+1)-A (pay p) p j) =
        loss p j + (other p j - p*(C p j*((4*j+2)/(j+2))*p^2)) by linarith only [a,b],
        loss_eq _ _ h,other_eq _ _ h,cprev lo hi _ h,cnext p j]
    unfold KA ka H
    field_simp
    ring
  · apply mul_left_cancel₀ hp.ne'
    rw [show p*(B (pay p) p (j+1)-B (pay p) p j) =
        loss p (j+1) + (other p j - p*(C p j*((4*j+2)/(j+2))*p^2)) by linarith only [d,b],
        loss_eq _ _ (by omega),other_eq _ _ h,Nat.add_sub_cancel,cprev lo hi _ h,cnext p (j+1),cnext p j]
    unfold KB kb H
    push_cast
    field_simp
    ring
end
end EvenProof
