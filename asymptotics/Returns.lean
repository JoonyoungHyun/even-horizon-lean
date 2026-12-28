import Blocks
namespace EvenProof
noncomputable section
variable {p : ℝ} {m : ℕ}
lemma prefixBound (hm : 50 ≤ m) (hp : cutoff (2*m) ≤ p) (hi : p ≤ 0.5)
    (k : ℕ) (hk : m-9 ≤ k) (ku : k < m) :
    let M := max 0 (B (pay p) p k)
    ∀ n, 3 ≤ n → n ≤ 2*k+2 → ∀ i, 0 ≤ Y (pay p) p n i ∧ Y (pay p) p n i ≤ M := by
  intro M
  have lo := (record m hm).1.trans hp
  have w := prepare hm hp hi
  have g := gainBounds hm lo hi (identities lo hi)
  have h0 : 0 ≤ M := le_max_left _ _
  have h1 (j : ℕ) (a : m-9 ≤ j) (b : j ≤ k) : B (pay p) p j ≤ M := by
    apply le_trans _ (le_max_right _ _)
    induction b using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ i h ih =>
      have z := g.low i a (by omega)
      exact le_trans (by linarith [g.pos]) (ih (by omega))
  have h2 (j : ℕ) (a : 2 ≤ j) (b : j ≤ k) : B (pay p) p j ≤ M := by
    rcases le_total j (m-9) with h|h
    · exact (g.early j a h).trans (max_le h0 (h1 _ le_rfl hk))
    · exact h1 j h b
  suffices ∀ n, 3 ≤ n → n ≤ 2*k+2 → ∀ i, 0 ≤ forced (pay p) p m n i ∧ forced (pay p) p m n i ≤ M by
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

lemma blockEq (hm : 50 ≤ m) (hp : cutoff (2*m) ≤ p) (hi : p ≤ 0.5)
    (j : ℕ) (l : m-8 ≤ j) (u : j < m) :
    Y (pay p) p (2*(j+1)) = blk p (max 0 (B (pay p) p j)) (Y (pay p) p (2*j)) := by
  have w := prepare hm hp hi
  have e (n : ℕ) (hn : n ≤ 2*m) : forced (pay p) p m n = Y (pay p) p n := by
    funext i; simp only [forced,if_neg (show n ≠ 2*m+2 by omega)]
  have b := prefixBound hm hp hi (j-1) (by omega) (by omega) (2*j) (by omega) (by omega)
  have g := gainBounds hm ((record m hm).1.trans hp) hi (identities ((record m hm).1.trans hp) hi)
  have h := g.low (j-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at h
  have t : B (pay p) p (j-1) ≤ B (pay p) p j := by linarith [g.pos]
  have lo := (record m hm).1.trans hp
  funext i
  rw [←e _ (by omega), w.even _ (by omega) (by omega),show 2*(j+1)-1=2*j+1 by omega]
  unfold blk
  congr 1
  funext k
  rw [w.odd _ (by omega) (by omega),e _ (by omega)]
  split
  · have low : 0 ≤ P p (Y (pay p) p (2*j)) k :=
      add_nonneg (mul_nonneg (by linarith) (b _).1) (mul_nonneg (by linarith) (b _).1)
    have up := Pmono (i:=k) lo hi (b _).2 (b _).2
    exact le_antisymm (max_le (le_max_right _ _) (up.trans (max_le_max le_rfl t)))
      (max_le (low.trans (le_max_right _ _)) (le_max_left _ _))
  · rfl

def gain (m j : ℕ) := B (pay (cutoff (2*m))) (cutoff (2*m)) (m-j)
def evenGain (m : ℕ) := A (pay (cutoff (2*m))) (cutoff (2*m)) m
lemma decompose (hm : 50 ≤ m) (eq : p = cutoff (2*m)) :
    evenGain m = four p (max 0 (gain m 1)) (max 0 (gain m 2)) (max 0 (gain m 3))
      (max 0 (gain m 4)) (Y (pay p) p (2*(m-4))) := by
  unfold evenGain gain
  rw [←eq]
  have hi : p ≤ 0.5 := by linarith [(root (by omega : 4 ≤ 2*m)).2.1]
  have tie := sub_eq_zero.mp (root (by omega : 4 ≤ 2*m)).2.2
  rw [←eq] at tie
  have y : Y (pay p) p (2*m) 1 = A (pay p) p m := by
    have vh (n : ℕ) (hn : 0 < n) : V (pay p) p n 1 = max (pay p n) (W (pay p) p n) := by
      cases n with
      | zero => omega
      | succ n => rw [V,if_pos rfl]; rfl
    rw [Y,vh _ (by omega),tie,max_self,A]
  have z (j : ℕ) (a : 1 ≤ j) (b : j ≤ 4) :
      Y (pay p) p (2*(m-(j-1))) =
      blk p (max 0 (B (pay p) p (m-j))) (Y (pay p) p (2*(m-j))) := by
    rw [show m-(j-1)=m-j+1 by omega]
    exact blockEq hm eq.ge hi _ (by omega) (by omega)
  have z1 := z 1 le_rfl (by decide)
  simp only [Nat.sub_self,Nat.sub_zero] at z1
  rw [←y,z1,z 2 (by decide) (by decide),z 3 (by decide) (by decide),z 4 (by decide) le_rfl]
  rfl
#print axioms decompose
end
end EvenProof
