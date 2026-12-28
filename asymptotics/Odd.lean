import Localize
namespace EvenProof
noncomputable section
variable {p : ℝ} {m : ℕ}
lemma premium (hm : 50 ≤ m) (hp : cutoff (2*m) ≤ p) (hi : p ≤ 0.5) :
    let M := max 0 (B (pay p) p m - 180000 * (C p m/1000000))
    ∀ n, 3 ≤ n → n ≤ 2*m → ∀ i, 0 ≤ Y (pay p) p n i ∧ Y (pay p) p n i ≤ M := by
  intro M
  have lo := (record m hm).1.trans hp
  have w := prepare hm hp hi
  have g := gainBounds hm lo hi (identities lo hi)
  have h0 : 0 ≤ M := le_max_left _ _
  have h1 (j : ℕ) (a : m-9 ≤ j) (b : j < m) : B (pay p) p j ≤ M := by
    apply le_trans (telescope hm g j a b.le)
    apply le_trans _ (le_max_right _ _)
    have e : (1:ℝ) ≤ ↑(m-j : ℕ) := by exact_mod_cast (by omega : 1 ≤ m-j)
    linarith only [mul_le_mul_of_nonneg_right e g.pos.le]
  have h2 (j : ℕ) (a : 2 ≤ j) (b : j < m) : B (pay p) p j ≤ M := by
    rcases le_total j (m-9) with h|h
    · exact (g.early j a h).trans (max_le h0 (h1 _ le_rfl (by omega)))
    · exact h1 j h b
  suffices ∀ n, 3 ≤ n → n ≤ 2*m → ∀ i, 0 ≤ forced (pay p) p m n i ∧ forced (pay p) p m n i ≤ M by
    intro n a b i
    simpa only [forced,if_neg (show n ≠ 2*m+2 by omega)] using this n a b i
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro a b i
    by_cases h : n = 2
    · subst n; rw [w.start]; exact ⟨le_rfl,h0⟩
    have l := ih (by omega) (by omega) (i-1)
    have r := ih (by omega) (by omega) (i+1)
    have u := Pmono lo hi l.2 r.2
    have v : 0 ≤ P p (forced (pay p) p m n) i :=
      add_nonneg (mul_nonneg (by linarith) l.1) (mul_nonneg (by linarith) r.1)
    by_cases he : n+1 = 2*((n+1)/2)
    · rw [he,w.even _ (by omega) (by omega),show 2*((n+1)/2)-1=n by omega]
      exact ⟨v,u⟩
    · have h' : n=2*(n/2) := by omega
      rw [show n+1=2*(n/2)+1 by omega,w.odd _ (by omega) (by omega),←h']
      split
      · exact ⟨v.trans (le_max_right _ _),max_le (h2 _ (by omega) (by omega)) u⟩
      · exact ⟨v,u⟩

lemma oddBounds (hm : 50 ≤ m) (hp : cutoff (2*m) ≤ p) (hi : p ≤ 0.5) :
    let z := W (pay p) p (2*m+1) - F (pay p) p (2*m+1-3) 1
    0 ≤ z ∧ (0 < B (pay p) p m → z < B (pay p) p m) := by
  have lo := (record m hm).1.trans hp
  have h := premium hm hp hi (2*m) (by omega) le_rfl
  dsimp only
  unfold W
  rw [←wait_premium _ (by omega)]
  simp only [Nat.add_sub_cancel]
  constructor
  · exact add_nonneg (mul_nonneg (by linarith) (h _).1) (mul_nonneg (by linarith) (h _).1)
  · intro e
    apply lt_of_le_of_lt (Pmono lo hi (h _).2 (h _).2)
    exact max_lt e (by linarith [cpos lo hi m])

theorem oddExact (hm : 50 ≤ m) :
    cutoff (2*m) < cutoff (2*m+1) ∧
    B (pay (cutoff (2*m+1))) (cutoff (2*m+1)) m = 0 := by
  have lo := (record m hm).1
  have r := root (by omega : 4 ≤ 2*m)
  have hi : cutoff (2*m) ≤ 0.5 := by linarith [r.2.1]
  have a := (premium hm le_rfl hi (2*m) (by omega) le_rfl 1).1
  have vh (n : ℕ) (hn : 0 < n) (u : ℝ) :
      V (pay u) u n 1 = max (pay u n) (P u (V (pay u) u (n-1)) 1) := by
    cases n with
    | zero => omega
    | succ n => rw [V,if_pos rfl];rfl
  rw [Y,vh _ (by omega)] at a
  have tie := sub_eq_zero.mp r.2.2
  unfold W at tie
  rw [tie,max_self] at a
  have b : 0 < B (pay (cutoff (2*m))) (cutoff (2*m)) m := by
    have v := mul_pos (jumpPos m (by exact_mod_cast hm) lo hi) (cpos lo hi m)
    rw [←(identities lo hi).jump m hm,A] at v
    linarith
  have e := (oddBounds hm le_rfl hi).2 b
  unfold B at e
  have lt := strictStop (by omega : 4 ≤ 2*m+1) r.1 (by linarith) ((sub_lt_sub_iff_right _).mp e)
  refine ⟨lt,?_⟩
  have r' := root (by omega : 4 ≤ 2*m+1)
  have z := oddBounds hm lt.le (by linarith [r'.2.1])
  rw [sub_eq_zero.mp r'.2.2] at z
  exact le_antisymm (le_of_not_gt fun h => (lt_irrefl _) (z.2 h)) z.1
#print axioms oddExact
end
end EvenProof
