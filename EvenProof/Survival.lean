import EvenProof.Gradient
namespace EvenProof
noncomputable section
def S (p : ℝ) : ℕ → ℕ → ℝ
  | 0,_ => 1
  | n+1,0 => (1-p)*S p n 1
  | n+1,i+1 => p*S p n i+(1-p)*S p n (i+2)

lemma dropS (p : ℝ) (n i : ℕ) : S p n i - S p (n+1) i = p*R p n i := by
  induction n generalizing i with
  | zero => cases i <;> simp [S,R]
  | succ n ih =>
    cases i with
    | zero =>
      have e (j : ℕ) : S p (j+1) 0=(1-p)*S p j 1 := by rw [S]
      rw [e n,e (n+1),R]
      linear_combination (1-p) * ih 1
    | succ i =>
      have e (j : ℕ) : S p (j+1) (i+1) = p*S p j i+(1-p)*S p j (i+2) := by rw [S]
      rw [e n,e (n+1),R]
      linear_combination p * ih i + (1-p) * ih (i+2)

lemma survivalPay (p : ℝ) (hp : p < 1) (n : ℕ) : S p n 1 = pay p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := dropS p n 1
    unfold pay at *
    by_cases he : n%2=0
    · rw [parity _ _ _ (by omega)] at h
      rw [show (n+1)/2=n/2 by omega];linarith
    · let j := n/2
      have e : n=2*j+1 := by unfold j;omega
      have a := return_even p (j+1)
      rw [show 2*(j+1)=n+1 by omega,R] at a
      have b := csucc p j
      rw [←a] at b
      have eq : p*R p n 1=C p j*((4*j+2)/(j+2))*p^2 := by
        apply mul_left_cancel₀ (sub_ne_zero.mpr hp.ne')
        field_simp
        linear_combination p*b
      rw [show (n+1)/2=j+1 by omega,u,←eq]
      change S p n 1 = u p j at ih
      linarith

lemma spos {p : ℝ} (hp : 0 < p) (hq : p < 1) (n i : ℕ) : 0 < S p n i := by
  have a : 0 < 1-p := sub_pos.mpr hq
  induction n generalizing i with
  | zero => exact one_pos
  | succ n ih =>
    cases i with
    | zero => exact mul_pos a (ih 1)
    | succ i => exact add_pos (mul_pos hp (ih i)) (mul_pos a (ih _))

lemma sdiff {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1/2) (n : ℕ) :
    0 ≤ S a n 0-S b n 0 ∧ S a n 0-S b n 0 ≤ S a (n+1) 0-S b (n+1) 0 := by
  have r : ∀ t, a*R a t 0 ≤ b*R b t 0 := by
    intro t
    by_cases h : t%2=1
    · rw [parity a t _ (by omega),parity b t _ (by omega)];simp
    · rw [show t=2*(t/2) by omega,return_even,return_even]
      unfold C
      have hp : 0 ≤ a*(1-a) := mul_nonneg ha.le (by linarith)
      have hq : a*(1-a) ≤ b*(1-b) := by nlinarith
      exact mul_le_mul hab.le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hq _) (by positivity))
        (by positivity) (ha.trans hab).le
  have d (t : ℕ) : S a t 0-S b t 0 ≤ S a (t+1) 0-S b (t+1) 0 := by
    linarith only [dropS a t 0,dropS b t 0,r t]
  refine ⟨?_, d n⟩
  induction n with
  | zero => simp [S]
  | succ n ih => exact ih.trans (d n)
end
end EvenProof
