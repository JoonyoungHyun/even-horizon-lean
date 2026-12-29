import Extension.Baseline
import Extension.Mass
open EvenProof
noncomputable section
namespace Signed
lemma mass_closed (p : ℝ) (n : ℕ) :
    mass p n = beta n * (1-bias p ^ 2)^n := by
  unfold mass beta bias C
  rw [show 1-(1-2*p)^2 = 4*(p*(1-p)) by ring,mul_pow]
  field_simp
  simp only [mul_pow]
  ring
variable {p : ℝ}
theorem gains (lo : 0.49 ≤ p) (hi : p ≤ 0.5) (n : ℕ) (h : 2 ≤ n) :
    A (pay p) p n = common p (maj p n) + mass p n * evenR p n ∧
    B (pay p) p n = common p (maj p n) + mass p n * oddR p n := by
  have hp : 0 < p := by linarith
  have hq : p < 1 := by linarith
  have j (k : ℕ) (a : 2 ≤ k) :
      B (pay p) p k - A (pay p) p k = mass p k * (oddR p k - evenR p k) := by
    rw [(formulas lo hi k a).1,convStep hp hq (by exact_mod_cast a),mass]
    field_simp
    ring
  induction n, h using Nat.le_induction with
  | base =>
    have b := oddTwo lo hi
    push_cast
    have z := j 2 le_rfl
    push_cast at z
    exact ⟨by linarith only [b,z],b⟩
  | succ n h ih =>
    have a := (formulas lo hi n h).2.1
    have v := rationalStep hp hq (by exact_mod_cast h : (2:ℝ) ≤ n)
    have k : mass p (n+1) = C p n * (4*n+2) * (p*(1-p)) := by
      rw [mass,←csucc p n,Nat.cast_add,Nat.cast_one];ring
    have e : A (pay p) p (n+1) = common p (maj p (n+1)) + mass p (n+1) * evenR p (n+1:ℕ) := by
      rw [maj,k,Nat.cast_add,Nat.cast_one]
      have u := ih.1
      unfold common mass at u ⊢
      linear_combination a + u - C p n * v
    exact ⟨e,by linarith only [e,j (n+1) (by omega)]⟩
#print axioms gains
end Signed
