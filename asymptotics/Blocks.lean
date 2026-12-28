import Odd
namespace EvenProof
noncomputable section
def w2 (p : ℝ) := p^2*(1-p)
def w3 (p : ℝ) := p^3*(1-p)*(2-p)
def w4 (p : ℝ) := p^4*(1-p)*(9+8*(1-2*p)+3*(1-2*p)^2)/4
def blk (p b : ℝ) (v : ℕ → ℝ) := P p (fun i => if i=1 then b else P p v i)
def four (p u b c d : ℝ) (v : ℕ → ℝ) := blk p u (blk p b (blk p c (blk p d v))) 1
lemma blkMono {p b c : ℝ} {v w : ℕ → ℝ} (l : 0 ≤ p) (h : p ≤ 1) (e : b ≤ c)
    (f : ∀ i, v i ≤ w i) : ∀ i, blk p b v i ≤ blk p c w i := by
  have t {r s : ℕ → ℝ} (g : ∀ i, r i ≤ s i) (i : ℕ) : P p r i ≤ P p s i :=
    add_le_add (mul_le_mul_of_nonneg_left (g _) l) (mul_le_mul_of_nonneg_left (g _) (sub_nonneg.mpr h))
  apply t
  intro i
  split
  · exact e
  · exact t f i
lemma fourMono {p b c d b' c' d' : ℝ} {v w : ℕ → ℝ} (l : 0 ≤ p) (h : p ≤ 1) (u : ℝ)
    (a : b ≤ b') (e : c ≤ c') (g : d ≤ d') (f : ∀ i, v i ≤ w i) :
    four p u b c d v ≤ four p u b' c' d' w :=
  blkMono l h le_rfl (blkMono l h a (blkMono l h e (blkMono l h g f))) 1
set_option maxHeartbeats 3000000 in
lemma fourConst (p u b c d z : ℝ) : four p u b c d (fun _ => z) =
    z + w2 p*(b-z) + w3 p*(c-z) + w4 p*(d-z) := by
  norm_num [four,blk,P,w2,w3,w4]
  ring
#print axioms fourConst
end
end EvenProof
