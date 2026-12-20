import EvenProof.Polys
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Choose.Central
namespace EvenProof
noncomputable section
def C (p : ℝ) (j : ℕ) : ℝ := (j.centralBinom : ℝ)/(j+1)*(p*(1-p))^j

variable {p : ℝ} {m : ℕ}
lemma cpos (lo : 0.49 ≤ p) (hi : p ≤ 0.5) (j : ℕ) : 0 < C p j := by
  have h := Nat.centralBinom_pos j
  have a : 0 < p := by linarith
  have b : 0 < 1-p := by linarith
  unfold C; positivity
lemma csucc (p : ℝ) (j : ℕ) :
    C p (j+1) * (j+2) = C p j * (4*j+2) * (p*(1-p)) := by
  have h : ((j:ℝ)+1)*(↑(j+1).centralBinom:ℝ) = 2*(2*(j:ℝ)+1)*j.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ j
  unfold C
  push_cast
  rw [pow_succ]
  field_simp
  linear_combination ((j:ℝ)+2) * (p*(1-p))^j * (p*(1-p)) * h

lemma ccompare (lo : 0.49 ≤ p) (hi : p ≤ 0.5) (j : ℕ) (hj : 40 ≤ j) :
    C p (j+1) ≤ C p j ∧ C p j ≤ (26/25)*C p (j+1) := by
  have h := csucc p j
  have z := cpos lo hi j
  have h40 : (40:ℝ) ≤ j := by exact_mod_cast hj
  have l : 0.2499 ≤ p*(1-p) := by nlinarith
  have u : p*(1-p) ≤ 0.25 := by nlinarith [sq_nonneg (p-0.5)]
  constructor
  · apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < j+2)
    rw [h,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) z.le
  · apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < j+2)
    rw [mul_assoc (26/25 : ℝ),h]
    have e : (j:ℝ)+2 ≤ (26/25)*((4*j+2)*(p*(1-p))) := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left e z.le]

lemma rangeC (lo : 0.49 ≤ p) (hi : p ≤ 0.5) (j : ℕ) (hj : 40 ≤ j) (le : j ≤ m) :
    C p m ≤ C p j ∧ C p j ≤ (26/25)^(m-j)*C p m := by
  induction le using Nat.decreasingInduction with
  | self => simp
  | of_succ k hk ih =>
    obtain ⟨a,b⟩ := ccompare lo hi k hj
    obtain ⟨d,e⟩ := ih (by omega)
    rw [show m-k=m-(k+1)+1 by omega,pow_succ',mul_assoc]
    exact ⟨d.trans a,b.trans (mul_le_mul_of_nonneg_left e (by norm_num))⟩

structure Identities (p : ℝ) (U : ℕ → ℝ) : Prop where
  a : ∀ j : ℕ, 50 ≤ j → A U p (j+1)-A U p j = KA j p*C p j
  b : ∀ j : ℕ, 7 ≤ j → B U p (j+1)-B U p j = KB j p*C p j
  jump : ∀ j : ℕ, 50 ≤ j → B U p j-A U p j = J j p*C p j
  small : ∀ j, 2 ≤ j → j ≤ 7 → B U p j ≤ 0

theorem gainBounds {U : ℕ → ℝ} (hm : 50 ≤ m) (lo : 0.49 ≤ p) (hi : p ≤ 0.5)
    (I : Identities p U) : GainBounds m (B U p) (A U p m) (A U p (m+1)) (C p m/1000000) where
  pos := div_pos (cpos lo hi m) (by norm_num)
  jump := by
    rw [I.jump m hm]
    linarith only [mul_le_mul_of_nonneg_right (jump110 m p (by exact_mod_cast hm) lo hi) (cpos lo hi m).le]
  growth := by
    rw [I.a m hm]
    linarith only [mul_le_mul_of_nonneg_right (a22 m p (by exact_mod_cast hm) lo hi) (cpos lo hi m).le]
  early j hj hj' := by
    by_cases h : j ≤ 7
    · exact (I.small j hj h).trans (le_max_left _ _)
    apply le_trans _ (le_max_right _ _)
    have mon : ∀ n, j ≤ n → B U p j ≤ B U p n := by
      intro n h'
      induction h' with
      | refl => exact le_rfl
      | @step k hk ih =>
        change j ≤ k at hk
        apply ih.trans
        apply sub_nonneg.mp
        rw [I.b k (by omega)]
        exact mul_nonneg (b0 k p (by exact_mod_cast (show 7 ≤ k by omega)) lo hi) (cpos lo hi k).le
    exact mon _ hj'
  low j hj hj' := by
    rw [I.b j (by omega)]
    have u := (rangeC lo hi j (by omega) hj'.le).1
    linarith only [u,mul_le_mul_of_nonneg_right (b18 j p (by exact_mod_cast (show 40 ≤ j by omega)) lo hi) (cpos lo hi j).le]
  high j hj hj' := by
    rw [I.b j (by omega)]
    have u := (rangeC lo hi j (by omega) hj'.le).2
    linarith only [u,mul_le_mul_of_nonneg_right (b38 j p (by exact_mod_cast (show 40 ≤ j by omega)) lo hi) (cpos lo hi j).le]
end
end EvenProof
