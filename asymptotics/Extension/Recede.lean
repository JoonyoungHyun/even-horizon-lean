import Extension.Entry
open Real
noncomputable section
namespace Signed
namespace Scaled
def back (p n : ℝ) (r : ℝ × ℝ) :=
  let m := r.1*n/((n-1/2)*(1-bias p^2))
  (m,r.2-bias p*m/2)
def shift (p n : ℝ) (r : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => r
  | i+1 => back p (n-i) (shift p n r i)
def pair (p : ℝ) (m : ℕ) := (mass p m,maj p m)
lemma back_step {p : ℝ} (l : 0.49 ≤ p) (h : p < 1/2) (m : ℕ) :
    back p ((m:ℝ)+1) (pair p (m+1)) = pair p m := by
  have a : 0 < 1-bias p^2 := by unfold bias;nlinarith
  have b : (m:ℝ)+1-1/2 = m+1/2 := by ring
  have t : mass p (m+1)*((m:ℝ)+1)/(((m:ℝ)+1-1/2)*(1-bias p^2)) = mass p m := by
    rw [mass_closed,mass_closed,beta_step,pow_succ,b]
    field_simp
    ring
  unfold back pair
  dsimp only
  rw [t,maj,add_sub_cancel_right]
lemma shifts {p : ℝ} (l : 0.49 ≤ p) (h : p < 1/2) {m i : ℕ} (hi : i ≤ m) :
    shift p m (pair p m) i = pair p (m-i) := by
  induction i with
  | zero => simp [shift]
  | succ i ih =>
    rw [shift,ih (by omega),←Nat.cast_sub (by omega : i ≤ m),
      show m-i=m-(i+1)+1 by omega,Nat.cast_add,Nat.cast_one,back_step l h]
#print axioms shifts
end Scaled
end Signed
