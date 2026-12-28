import EvenProof.Gains
namespace EvenProof
noncomputable section
def R (p : ℝ) : ℕ → ℕ → ℝ
  | 0,i => if i=0 then 1 else 0
  | n+1,0 => (1-p)*R p n 1
  | n+1,i+1 => p*R p n i+(1-p)*R p n (i+2)

theorem parity (p : ℝ) (n i : ℕ) (h : (n+i)%2=1) : R p n i=0 := by
  induction n generalizing i with
  | zero => rw [R,if_neg (by omega)]
  | succ n ih =>
    cases i with
    | zero => rw [R,ih _ (by omega),mul_zero]
    | succ i => rw [R,ih _ (by omega), ih _ (by omega)];ring

theorem ballot (p : ℝ) (j i : ℕ) :
    R p (2*j+i) i = (((2*j+i).choose (j+i) : ℝ)-((2*j+i).choose (j+i+1):ℝ))*p^(j+i)*(1-p)^j := by
  induction j generalizing i with
  | zero =>
    induction i with
    | zero => norm_num [R]
    | succ i ih =>
      simp only [Nat.zero_add,Nat.mul_zero] at ih ⊢
      rw [R,ih]
      have out (n k : ℕ) (h : n < k) : R p n k = 0 := by
        induction n generalizing k with
        | zero => rw [R,if_neg (by omega)]
        | succ n ih =>
          cases k with
          | zero => omega
          | succ k => rw [R, ih _ (by omega),ih _ (by omega)]; ring
      rw [out _ _ (by omega)]
      simp [pow_succ,mul_comm]
  | succ j ih =>
    induction i with
    | zero =>
      simp only [Nat.add_zero]
      rw [show 2*(j+1)=2*j+1+1 by omega,R, ih 1]
      rw [Nat.choose_succ_succ (2*j+1) j,Nat.choose_succ_succ (2*j+1) (j+1),Nat.choose_symm_half j]
      push_cast
      ring
    | succ i hi =>
      rw [show 2*(j+1)+(i+1) = 2*(j+1)+i+1 by omega,R,hi,
        show 2*(j+1)+i=2*j+(i+2) by omega]
      rw [ih (i+2),show j+1+(i+1)=j+1+i+1 by omega,
          Nat.choose_succ_succ (2*j+(i+2)) (j+1+i),
          Nat.choose_succ_succ (2*j+(i+2)) (j+1+i+1)]
      rw [show j+(i+2)=j+1+i+1 by omega]
      push_cast; rw [pow_succ (1-p) j,pow_succ p (j+1+i)]; ring

lemma return_even (p : ℝ) (j : ℕ) : R p (2*j) 0 = C p j := by
  have h := ballot p j 0
  simp only [Nat.add_zero] at h
  rw [h,C,Nat.centralBinom_eq_two_mul_choose,mul_pow]
  have e := Nat.succ_mul_choose_eq (2*j) j
  rw [Nat.choose_succ_succ] at e
  have a : (2*(j:ℝ)+1)*(↑((2*j).choose j):ℝ) =
      ((↑((2*j).choose j):ℝ)+↑((2*j).choose (j+1)))*(j+1) := by exact_mod_cast e
  field_simp
  linear_combination (p^j*(1-p)^j) * a
end
end EvenProof
