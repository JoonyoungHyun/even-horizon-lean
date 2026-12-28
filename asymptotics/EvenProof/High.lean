import EvenProof.Threshold
namespace EvenProof
noncomputable section

def L (p : ℝ) : ℕ → ℕ → ℝ
  | 0,i => if i ≤ 1 then 1 else 0
  | n+1,i => P p (L p n) i

lemma diffL (p : ℝ) (n i : ℕ) :
    p*(L p n i-L p n (i+1))=R p (n+1) i := by
  induction n generalizing i with
  | zero =>
    match i with
    | 0 | 1 | k+2 => simp [L,R]
  | succ n ih =>
    rw [L,L]; unfold P
    cases i with
    | zero =>
      rw [R,←ih];norm_num;ring
    | succ i =>
      rw [R,←ih,←ih]; simp;ring

lemma dual {p : ℝ} (hp : 0 < p) (_hq : p < 1) (n : ℕ) : L p n 0 = S (1-p) n 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : R p (n+1) 0 = R (1-p) (n+1) 0 := by
      by_cases b : (n+1)%2=1
      · rw [parity _ _ _ (by omega),parity _ _ _ (by omega)]
      · rw [show n+1=2*((n+1)/2) by omega,return_even,return_even]
        unfold C; rw [sub_sub_cancel,mul_comm (1-p)]
    rw [←diffL p n 0,R,sub_sub_cancel] at e
    have v := mul_left_cancel₀ hp.ne' e
    rw [L,P]
    norm_num
    linarith only [dropS (1-p) n 1,v,ih,congrArg (fun z => p*z) v]

lemma nonnegR {p : ℝ} (hp : 0 < p) (hq : p < 1) (n i : ℕ) : 0 ≤ R p n i := by
  have a : 0 < 1-p := by linarith
  induction n generalizing i with
  | zero => unfold R;split <;> norm_num
  | succ n ih =>
    cases i with
    | zero => exact mul_nonneg a.le (ih 1)
    | succ i => exact add_nonneg (mul_nonneg hp.le (ih i)) (mul_nonneg a.le (ih _))

lemma surv_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (n i : ℕ) :
    S b n i ≤ S a n i := by
  have a1 : a < 1 := by linarith
  have b0 : 0 < b := by linarith
  have mono (k j : ℕ) : S a k j ≤ S a k (j+1) := by
    induction k generalizing j with
    | zero => exact le_rfl
    | succ k ih =>
      cases j with
      | zero =>
        rw [S,S]
        exact le_add_of_nonneg_of_le (mul_nonneg ha.le (spos ha a1 _ _).le)
          (mul_le_mul_of_nonneg_left (ih 1) (by linarith))
      | succ j =>
        have e (l : ℕ) : S a (k+1) (l+1) = a*S a k l+(1-a)*S a k (l+2) := by rw [S]
        rw [e,e]
        exact add_le_add (mul_le_mul_of_nonneg_left (ih j) ha.le)
           (mul_le_mul_of_nonneg_left (ih (j+2)) (by linarith))
  induction n generalizing i with
  | zero => exact le_rfl
  | succ n ih =>
    cases i with
    | zero =>
      exact mul_le_mul (by linarith : 1-b ≤ 1-a) (ih 1) (spos b0 hb _ _).le (by linarith)
    | succ i =>
      rw [S,S]
      linarith only [mul_le_mul_of_nonneg_left (ih i) b0.le,
        mul_le_mul_of_nonneg_left (ih (i+2)) (by linarith : 0 ≤ 1-b),
        mul_le_mul_of_nonneg_left ((mono n i).trans (mono n (i+1))) (sub_nonneg.mpr hab)]

def G (p : ℝ) (n i : ℕ) := p*L p n (i-1)+(1-p)*L p n i
lemma PG (p : ℝ) (n i : ℕ) :
    P p (G p n) i = G p (n+1) i + (if i=0 then (1-p)*R p (n+1) 0 else 0) := by
  rw [←diffL]; unfold G
  cases i with
  | zero => simp [L,P];ring
  | succ i => simp [L,P];ring

lemma valStep (p : ℝ) (n i : ℕ) : P p (val p n) i ≤ val p (n+1) i := by
  unfold val;rw [V];split
  · exact le_max_right _ _
  · exact le_rfl

lemma major {p : ℝ} (hp : 0 < p) (hq : p < 1) (n i : ℕ) :
    G p n i ≤ val p (n+1) i := by
  have q : 0 < 1-p := by linarith
  induction n generalizing i with
  | zero =>
    match i with
    | 0 | 1 | 2 | k+3 =>
      all_goals simp [val,V,P,G,L,pay,u]
  | succ n ih =>
    apply le_trans _ (valStep _ _ _)
    apply le_trans (b:=P p (G p n) i)
    · rw [PG]; apply le_add_of_nonneg_right; split
      · exact mul_nonneg q.le (nonnegR hp hq _ _)
      · exact le_rfl
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _) hp.le) (mul_le_mul_of_nonneg_left (ih _) q.le)

lemma strictMajor {p : ℝ} (hp : 0 < p) (hq : p < 1) (n : ℕ) (hn : 2 ≤ n) :
    G p n 0 < val p (n+1) 0 := by
  have q : 0 < 1-p := by linarith
  induction n,hn using Nat.le_induction with
  | base =>
    apply lt_of_lt_of_le _ (valStep _ _ _)
    apply lt_of_lt_of_le (b:=P p (G p 1) 0)
    · rw [PG,if_pos rfl]
      apply lt_add_of_pos_right
      rw [show 1+1=2*1 by decide,return_even]
      unfold C; have h := Nat.centralBinom_pos 1; positivity
    exact add_le_add (mul_le_mul_of_nonneg_left (major hp hq _ _) hp.le)
      (mul_le_mul_of_nonneg_left (major hp hq _ _) q.le)
  | succ n _ ih =>
    apply lt_of_lt_of_le _ (valStep _ _ _)
    apply lt_of_le_of_lt (b:=P p (G p n) 0)
    · rw [PG,if_pos rfl]
      exact le_add_of_nonneg_right (mul_nonneg q.le (nonnegR hp hq _ _))
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left ih hp)
      (mul_le_mul_of_nonneg_left (major hp hq _ _) q.le)

theorem highD {p : ℝ} (hp : 1/2 ≤ p) (hq : p < 1) (n : ℕ) (hn : 4 ≤ n) :
    0 < D p n := by
  have b : 0 < p := by linarith
  obtain ⟨k,rfl⟩ : ∃ k, n=k+1+1 := ⟨n-2,by omega⟩
  unfold D W
  apply sub_pos.mpr
  rw [←survivalPay p hq]
  apply lt_of_le_of_lt (surv_mono (by linarith : 0 < 1-p) (by linarith : 1-p ≤ p) hq _ _)
  rw [←dual b hq,show L p (k+1+1) 0 = G p (k+1) 1 by simp [L,P,G],
      ←show P p (G p k) 1 = G p (k+1) 1 by simp [PG],Nat.add_sub_cancel]
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (strictMajor b hq k (by omega)) b)
    (mul_le_mul_of_nonneg_left (major b hq _ _) (by linarith))
end
end EvenProof
