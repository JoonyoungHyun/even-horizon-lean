import Seed
import EvenProof.Survival
namespace EvenProof
noncomputable section
def p0 : ℝ := 494619/1000000
lemma p0lt : p0 < 1 := by norm_num [p0]
lemma liftStep (v : List ℕ) (f : ℕ → ℝ) (n i : ℕ)
    (h : ∀ j, j ≤ i+1 → (rd v j : ℝ) = 1000000^n * f j) :
    (step 494619 v i : ℝ) = 1000000^(n+1) * P p0 f i := by
  unfold step P p0
  norm_num only [Nat.reduceSub,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [h _ (by omega),h _ (by omega),pow_succ]
  ring
lemma scaledS (n i : ℕ) (h : i+n ≤ 101) :
    (rd (tab 494619 100 n).1 i : ℝ) = 1000000^n * S p0 n i := by
  have hi : i < 100+2 := by omega
  induction n generalizing i with
  | zero => simp only [tab,rd,List.getElem?_replicate,if_pos hi,Option.getD_some,S,pow_zero,mul_one,Nat.cast_one]
  | succ n ih =>
    simp only [tab,rd,List.getElem?_ofFn,dif_pos hi,Option.getD_some]
    cases i with
    | zero =>
      rw [if_pos rfl,S]
      norm_num only [Nat.reduceSub,Nat.cast_mul,Nat.cast_ofNat]
      rw [show (((tab 494619 100 n).1[1]?.getD 0 : ℕ) : ℝ) = _ from ih 1 (by omega) (by omega),pow_succ]
      unfold p0
      ring
    | succ i =>
      rw [if_neg (by omega)]
      exact liftStep _ (S p0 n) n (i+1) (fun j hj => ih j (by omega) (by omega))
lemma rowV (n i : ℕ) (hi : i < 100+2) :
    rd (tab 494619 100 (n+1)).2 i =
      if i=1 then max (_root_.H 494619 (n+1)) (step 494619 (tab 494619 100 n).2 1)
      else step 494619 (tab 494619 100 n).2 i := by
  simp only [tab,rd,List.getElem?_ofFn,dif_pos hi,Option.getD_some]
  rfl
lemma scaledH (n : ℕ) (h : n ≤ 100) :
    (_root_.H 494619 n : ℝ) = 1000000^n * pay p0 n := by
  rw [_root_.H,scaledS n 1 (by omega),survivalPay p0 p0lt]
lemma scaledV (n i : ℕ) (h : i+n ≤ 101) :
    (rd (tab 494619 100 n).2 i : ℝ) = 1000000^n * V (pay p0) p0 n i := by
  induction n generalizing i with
  | zero =>
    have hi : i < 100+2 := by omega
    simp only [tab,rd,List.getElem?_ofFn,dif_pos hi,Option.getD_some,V,pow_zero,one_mul]
    split <;> simp
  | succ n ih =>
    have e := liftStep (tab 494619 100 n).2 (V (pay p0) p0 n) n i
      (fun j hj => ih j (by omega))
    rw [rowV n i (by omega),V]
    by_cases h1 : i = 1
    · subst i
      rw [if_pos rfl,if_pos rfl,Nat.cast_max,scaledH (n+1) (by omega),e,mul_max_of_nonneg _ _ (by positivity)]
    · rw [if_neg h1,if_neg h1,e]
lemma scaledG (n : ℕ) (l : 0 < n) (h : n ≤ 100) :
    (G 494619 n : ℝ) = 1000000^n * W (pay p0) p0 n := by
  unfold G W
  rw [liftStep _ (V (pay p0) p0 (n-1)) (n-1) 1 (fun j hj => scaledV _ _ (by omega)),Nat.sub_add_cancel l]
end
end EvenProof
