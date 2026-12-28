import EvenProof.Window
namespace EvenProof

-- U is the immediate payoff probability. State one is the only choice state.
def V (U : ℕ → ℝ) (p : ℝ) : ℕ → ℕ → ℝ
  | 0, i => if i ≤ 1 then 1 else 0
  | n+1,i => if i=1 then max (U (n+1)) (P p (V U p n) i) else P p (V U p n) i
def F (U : ℕ → ℝ) (p : ℝ) : ℕ → ℕ → ℝ
  | 0 => V U p 3
  | n+1 => P p (F U p n)
def Y (U : ℕ → ℝ) (p : ℝ) (n i : ℕ) := V U p n i - F U p (n-3) i
def W (U : ℕ → ℝ) (p : ℝ) (n : ℕ) := P p (V U p (n-1)) 1
def A (U : ℕ → ℝ) (p : ℝ) (j : ℕ) := U (2*j) - F U p (2*j-3) 1
def B (U : ℕ → ℝ) (p : ℝ) (j : ℕ) := U (2*j+1) - F U p (2*j+1-3) 1

variable {p : ℝ} {m : ℕ} {U : ℕ → ℝ}
lemma wait_premium (n : ℕ) (h : 4 ≤ n) (i : ℕ) :
    P p (Y U p (n-1)) i = P p (V U p (n-1)) i - F U p (n-3) i := by
  rw [show n-3=n-1-3+1 by omega,F]
  unfold P Y; ring

-- At the old and new even horizons the initial decision must be forced to wait.
-- At the old one this is also an optimal decision by indifference.
def forced (U : ℕ → ℝ) (p : ℝ) (m n i : ℕ) :=
  if n=2*m+2 then P p (Y U p (n-1)) i else Y U p n i

theorem bellmanWindow (hm : 50 ≤ m)
    (ev : ∀ j, 2 ≤ j → j ≤ m → U (2*j) ≤ W U p (2*j)) :
    Window m p (forced U p m) (B U p) where
  start i := by simp [forced,show 3≠2*m+2 by omega,Y,F]
  even j a b i := by
    rw [show forced U p m (2*j-1) = Y U p (2*j-1) by
      funext k; simp [forced,show 2*j-1≠2*m+2 by omega]]
    unfold forced
    split
    · rfl
    · rename_i h
      rw [wait_premium _ (by omega)]
      unfold Y
      congr 1
      conv => lhs; rw [show 2*j=(2*j-1)+1 by omega,V]
      rw [show 2*j-1+1=2*j by omega]
      split
      · subst i; exact max_eq_right (ev j a (by omega))
      · rfl
  odd j a b i := by
    rw [show forced U p m (2*j) = Y U p (2*j) by
      funext k; simp [forced,show 2*j≠2*m+2 by omega]]
    have r := wait_premium (U:=U) (p:=p) (2*j+1) (by omega) i
    rw [Nat.add_sub_cancel] at r
    rw [r,forced,if_neg (by omega),Y,V]
    split
    · subst i; unfold B; rw [max_sub_sub_right]
    · rfl

theorem oneStep (hm : 50 ≤ m) (lo : 0.49 ≤ p) (hi : p ≤ 0.5)
    (ev : ∀ j, 2 ≤ j → j < m → U (2*j) ≤ W U p (2*j))
    (tie : U (2*m) = W U p (2*m))
    {c : ℝ} (g : GainBounds m (B U p) (A U p m) (A U p (m+1)) c) :
    W U p (2*(m+1)) < U (2*(m+1)) := by
  have w := bellmanWindow (U:=U) (p:=p) hm (by
    intro j a b
    rcases b.eq_or_lt with rfl|h
    · exact tie.le
    · exact ev j a h)
  have e : forced U p m (2*m) 1 = A U p m := by
    rw [w.even m (by omega) (by omega)]
    rw [show forced U p m (2*m-1) = Y U p (2*m-1) by
      funext i; simp [forced,show 2*m-1≠2*m+2 by omega]]
    rw [wait_premium _ (by omega),A,tie]
    rfl
  have r := shortReturns hm lo hi w g e
  rw [forced,if_pos rfl,wait_premium _ (by omega),A,show 2*(m+1)=2*m+2 by omega] at r
  rw [show 2*(m+1)=2*m+2 by omega,W]
  exact (sub_lt_sub_iff_right _).mp r
end EvenProof
