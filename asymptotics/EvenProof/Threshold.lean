import EvenProof.Survival
namespace EvenProof
noncomputable section
def val (p : ℝ) := V (pay p) p
def D (p : ℝ) (n : ℕ) := W (pay p) p n - pay p n
def X (p : ℝ) (n : ℕ) := p*val p n 0 - S p n 0
def Z (p : ℝ) (n i : ℕ) := (1-p)^(i+1)*(val p n (i+2)-S p n (i+2)+S p n i)
def E (p : ℝ) (n : ℕ) := val p n 1-S p n 1

lemma valpos {p : ℝ} (hp : 0 < p) (hu : p < 1) (n i : ℕ) : 0 ≤ val p n i := by
  have hq : 0 < 1-p := by linarith
  unfold val
  induction n generalizing i with
  | zero => rw [V];split <;> norm_num
  | succ n ih =>
    have h : 0 ≤ P p (V (pay p) p n) i :=
      add_nonneg (mul_nonneg hp.le (ih _)) (mul_nonneg hq.le (ih _))
    rw [V];split
    · exact h.trans (le_max_right _ _)
    · exact h

lemma d_eq {p : ℝ} (h : p < 1) (n : ℕ) :
    D p (n+1) = X p n + Z p n 0 := by
  unfold D W X Z val
  rw [←survivalPay p h,S];simp [P];ring
lemma e_eq {p : ℝ} (h : p < 1) (n : ℕ) :
    E p (n+1) = max 0 (D p (n+1)) := by
  unfold E D val W
  rw [V,if_pos rfl,survivalPay p h,←max_sub_sub_right,sub_self,Nat.add_sub_cancel]

lemma x_eq (p : ℝ) (n : ℕ) :
    X p (n+1) = p*(X p n + S p n 0) + p*(1-p)*E p n - (1-p)*S p (n+1) 0 := by
  unfold X E val
  rw [V,if_neg (by decide),S]
  simp [P];ring

lemma z_zero (p : ℝ) (n : ℕ) :
    Z p (n+1) 0 = p*(1-p)*E p n + Z p n 1 := by
  unfold Z E val
  rw [V,if_neg (by decide)]
  simp [S,P];ring
lemma z_succ (p : ℝ) (n i : ℕ) :
    Z p (n+1) (i+1) = p*(1-p)*Z p n i + Z p n (i+2) := by
  unfold Z val
  rw [V,if_neg (by omega)]
  simp only [S,P,show i+1+2-1=i+2 by omega,pow_succ]
  ring

lemma coupled {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1/2) (n : ℕ) :
    X a n < X b n ∧ (∀ i, 0 ≤ Z a n i ∧ Z a n i ≤ Z b n i) ∧
    0 ≤ E a n ∧ E a n ≤ E b n := by
  have al : a < 1 := by linarith
  have bl : b < 1 := by linarith
  have mm {v w : ℝ} (h : 0 ≤ v ∧ v ≤ w) :
      0 ≤ a*(1-a)*v ∧ a*(1-a)*v ≤ b*(1-b)*w := by
    have s : 0 ≤ a*(1-a) := mul_nonneg ha.le (by linarith)
    have l : a*(1-a) ≤ b*(1-b) := by nlinarith
    exact ⟨mul_nonneg s h.1,mul_le_mul l h.2 h.1 (s.trans l)⟩
  induction n with
  | zero =>
    simp [X,Z,E,val,V,S,hab]
  | succ n ih =>
    obtain ⟨hx,hz,he⟩ := ih
    have mo := mm he
    refine ⟨?_,?_,?_⟩
    · rw [x_eq,x_eq]
      obtain ⟨hn,hs⟩ := sdiff ha hab hb n
      have px : 0 ≤ X b n+S b n 0 := by
        unfold X; rw [sub_add_cancel];exact mul_nonneg (ha.trans hab).le (valpos (ha.trans hab) bl n 0)
      have er : a*(S a n 0-S b n 0) ≤ (1-a)*(S a (n+1) 0-S b (n+1) 0) :=
        mul_le_mul (by linarith) hs hn (by linarith)
      linarith only [er,mo.2,mul_lt_mul_of_pos_left hx ha,
        mul_le_mul_of_nonneg_right hab.le px,mul_lt_mul_of_pos_right hab (spos (ha.trans hab) bl (n+1) 0)]
    · intro i
      cases i with
      | zero =>
        rw [z_zero,z_zero]
        exact ⟨add_nonneg mo.1 (hz 1).1,add_le_add mo.2 (hz 1).2⟩
      | succ i =>
        rw [z_succ,z_succ]
        exact ⟨add_nonneg (mm (hz i)).1 (hz _).1,add_le_add (mm (hz i)).2 (hz _).2⟩
    · rw [e_eq al,e_eq bl,d_eq al,d_eq bl]
      exact ⟨le_max_left _ _,max_le_max le_rfl (add_le_add hx.le (hz 0).2)⟩

theorem strictD {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1/2) {n : ℕ}
    (hn : 0 < n) : D a n < D b n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := coupled ha hab hb k
  rw [d_eq (by linarith : a < 1),d_eq (by linarith : b < 1)]
  exact add_lt_add_of_lt_of_le h.1 (h.2.1 0).2
end
end EvenProof
