import EvenProof.Differences
import Mathlib.Tactic.IntervalCases
namespace EvenProof
noncomputable section
set_option maxHeartbeats 4000000
variable {p : ℝ}

lemma two (lo : 0.49 ≤ p) (hi : p ≤ 0.5) :
    B (pay p) p 2 = -p^5 + 2*p^3 - p^2 - 2*p + 1 := by
  have f (n i : ℕ) : base p (n+1) i = p*base p n (i-1)+(1-p)*base p n (i+1) := by
    unfold base; rw [F]; rfl
  change u p 2 - base p 2 1 = _
  norm_num [f,three lo hi,vThree,u,C,Nat.centralBinom,Nat.choose]
  ring

lemma low2 (lo : 0.49 ≤ p) (hi : p ≤ 0.5) :
    B (pay p) p 2 = -p^5 + 2 * p^3 - p^2 - 2 * p + 1 := by
  exact two lo hi
lemma sign2 (lo : 0.49 ≤ p) (hi : p ≤ 0.5) :
    B (pay p) p 2 ≤ 0 := by
  rw [low2 lo hi]
  let x := 50 - 100*p
  have hx : 0 ≤ x := by unfold x; linarith
  have hX : x ≤ 1 := by unfold x; linarith
  have e : -p^5 + 2 * p^3 - p^2 - 2 * p + 1 = (x^5 - 250 * x^4 + 5000 * x^3 + 750000 * x^2 + 181250000 * x - 312500000) / 10000000000 := by
    unfold x; ring
  rw [e]
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  have h : ∀ n : ℕ, 0 ≤ x^n := fun n => pow_nonneg hx n
  have g : ∀ n : ℕ, x^n ≤ 1 := fun n => pow_le_one₀ hx hX
  linarith only [g 5, h 4, g 3, g 2, g 1]

lemma low3 (lo : 0.49 ≤ p) (hi : p ≤ 0.5) :
    B (pay p) p 3 = 4 * p^7 - 7 * p^6 - 5 * p^5 + 13 * p^4 - p^3 - 6 * p^2 + 1 := by
  have a := cross lo hi 2 (by decide)
  have b := fall lo hi 3 (by decide)
  rw [other_eq _ _ (by decide),low2 lo hi] at a
  rw [loss_eq _ _ (by decide)] at b
  norm_num [C,Nat.centralBinom,Nat.choose] at a b
  have hp : 0 < p := by linarith
  apply mul_left_cancel₀ hp.ne'
  linarith only [a,b]
lemma sign3 (lo : 0.49 ≤ p) (hi : p ≤ 0.5) :
    B (pay p) p 3 ≤ 0 := by
  rw [low3 lo hi]
  let x := 50 - 100*p
  have hx : 0 ≤ x := by unfold x; linarith
  have hX : x ≤ 1 := by unfold x; linarith
  have e : 4 * p^7 - 7 * p^6 - 5 * p^5 + 13 * p^4 - p^3 - 6 * p^2 + 1 = (-4 * x^7 + 700 * x^6 + 50000 * x^5 - 8250000 * x^4 - 375000000 * x^3 + 18125000000 * x^2 + 2687500000000 * x - 4687500000000) / 100000000000000 := by
    unfold x; ring
  rw [e]
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  have h : ∀ n : ℕ, 0 ≤ x^n := fun n => pow_nonneg hx n
  have g : ∀ n : ℕ, x^n ≤ 1 := fun n => pow_le_one₀ hx hX
  linarith only [h 7, g 6, g 5, h 4, h 3, g 2, g 1]

lemma low4 (lo : 0.49 ≤ p) (hi : p ≤ 0.5) :
    B (pay p) p 4 = -14 * p^9 + 43 * p^8 - 21 * p^7 - 52 * p^6 + 53 * p^5 + 6 * p^4 - 16 * p^3 - p^2 + 1 := by
  have a := cross lo hi 3 (by decide)
  have b := fall lo hi 4 (by decide)
  rw [other_eq _ _ (by decide),low3 lo hi] at a
  rw [loss_eq _ _ (by decide)] at b
  norm_num [C,Nat.centralBinom,Nat.choose] at a b
  have hp : 0 < p := by linarith
  apply mul_left_cancel₀ hp.ne'
  linarith only [a,b]
lemma sign4 (lo : 0.49 ≤ p) (hi : p ≤ 0.5) :
    B (pay p) p 4 ≤ 0 := by
  rw [low4 lo hi]
  let x := 50 - 100*p
  have hx : 0 ≤ x := by unfold x; linarith
  have hX : x ≤ 1 := by unfold x; linarith
  have e : -14 * p^9 + 43 * p^8 - 21 * p^7 - 52 * p^6 + 53 * p^5 + 6 * p^4 - 16 * p^3 - p^2 + 1 = (14 * x^9 - 2000 * x^8 - 250000 * x^7 + 28500000 * x^6 + 2250000000 * x^5 - 153750000000 * x^4 - 9437500000000 * x^3 + 259375000000000 * x^2 + 32890625000000000 * x - 54687500000000000) / 1000000000000000000 := by
    unfold x; ring
  rw [e]
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  have h : ∀ n : ℕ, 0 ≤ x^n := fun n => pow_nonneg hx n
  have g : ∀ n : ℕ, x^n ≤ 1 := fun n => pow_le_one₀ hx hX
  linarith only [g 9, h 8, h 7, g 6, g 5, h 4, h 3, g 2, g 1]

lemma low5 (lo : 0.49 ≤ p) (hi : p ≤ 0.5) :
    B (pay p) p 5 = 48 * p^11 - 204 * p^10 + 258 * p^9 + 45 * p^8 - 330 * p^7 + 181 * p^6 + 48 * p^5 - 45 * p^4 - 2 * p^3 - p^2 + 1 := by
  have a := cross lo hi 4 (by decide)
  have b := fall lo hi 5 (by decide)
  rw [other_eq _ _ (by decide),low4 lo hi] at a
  rw [loss_eq _ _ (by decide)] at b
  norm_num [C,Nat.centralBinom,Nat.choose] at a b
  have hp : 0 < p := by linarith
  apply mul_left_cancel₀ hp.ne'
  linarith only [a,b]
lemma sign5 (lo : 0.49 ≤ p) (hi : p ≤ 0.5) :
    B (pay p) p 5 ≤ 0 := by
  rw [low5 lo hi]
  let x := 50 - 100*p
  have hx : 0 ≤ x := by unfold x; linarith
  have hX : x ≤ 1 := by unfold x; linarith
  have e : 48 * p^11 - 204 * p^10 + 258 * p^9 + 45 * p^8 - 330 * p^7 + 181 * p^6 + 48 * p^5 - 45 * p^4 - 2 * p^3 - p^2 + 1 = (-48 * x^11 + 6000 * x^10 + 1020000 * x^9 - 99000000 * x^8 - 10200000000 * x^7 + 655000000000 * x^6 + 54750000000000 * x^5 - 2287500000000000 * x^4 - 156875000000000000 * x^3 + 3171875000000000000 * x^2 + 374218750000000000000 * x - 585937500000000000000) / 10000000000000000000000 := by
    unfold x; ring
  rw [e]
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  have h : ∀ n : ℕ, 0 ≤ x^n := fun n => pow_nonneg hx n
  have g : ∀ n : ℕ, x^n ≤ 1 := fun n => pow_le_one₀ hx hX
  linarith only [h 11, g 10, g 9, h 8, h 7, g 6, g 5, h 4, h 3, g 2, g 1]

lemma low6 (lo : 0.49 ≤ p) (hi : p ≤ 0.5) :
    B (pay p) p 6 = -165 * p^13 + 885 * p^12 - 1695 * p^11 + 971 * p^10 + 1047 * p^9 - 1694 * p^8 + 541 * p^7 + 250 * p^6 - 136 * p^5 - 3 * p^4 - 2 * p^3 - p^2 + 1 := by
  have a := cross lo hi 5 (by decide)
  have b := fall lo hi 6 (by decide)
  rw [other_eq _ _ (by decide),low5 lo hi] at a
  rw [loss_eq _ _ (by decide)] at b
  norm_num [C,Nat.centralBinom,Nat.choose] at a b
  have hp : 0 < p := by linarith
  apply mul_left_cancel₀ hp.ne'
  linarith only [a,b]
lemma sign6 (lo : 0.49 ≤ p) (hi : p ≤ 0.5) :
    B (pay p) p 6 ≤ 0 := by
  rw [low6 lo hi]
  let x := 50 - 100*p
  have hx : 0 ≤ x := by unfold x; linarith
  have hX : x ≤ 1 := by unfold x; linarith
  have e : -165 * p^13 + 885 * p^12 - 1695 * p^11 + 971 * p^10 + 1047 * p^9 - 1694 * p^8 + 541 * p^7 + 250 * p^6 - 136 * p^5 - 3 * p^4 - 2 * p^3 - p^2 + 1 = (165 * x^13 - 18750 * x^12 - 3975000 * x^11 + 352250000 * x^10 + 44018750000 * x^9 - 2745312500000 * x^8 - 273312500000000 * x^7 + 11696875000000000 * x^6 + 1013554687500000000 * x^5 - 30330078125000000000 * x^4 - 2214648437500000000000 * x^3 + 36103515625000000000000 * x^2 + 4100830078125000000000000 * x - 6042480468750000000000000) / 100000000000000000000000000 := by
    unfold x; ring
  rw [e]
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  have h : ∀ n : ℕ, 0 ≤ x^n := fun n => pow_nonneg hx n
  have g : ∀ n : ℕ, x^n ≤ 1 := fun n => pow_le_one₀ hx hX
  linarith only [g 13, h 12, h 11, g 10, g 9, h 8, h 7, g 6, g 5, h 4, h 3, g 2, g 1]

lemma low7 (lo : 0.49 ≤ p) (hi : p ≤ 0.5) :
    B (pay p) p 7 = 572 * p^15 - 3685 * p^14 + 9251 * p^13 - 10108 * p^12 + 989 * p^11 + 8632 * p^10 - 7693 * p^9 + 1335 * p^8 + 1149 * p^7 - 434 * p^6 - 4 * p^5 - 3 * p^4 - 2 * p^3 - p^2 + 1 := by
  have a := cross lo hi 6 (by decide)
  have b := fall lo hi 7 (by decide)
  rw [other_eq _ _ (by decide),low6 lo hi] at a
  rw [loss_eq _ _ (by decide)] at b
  norm_num [C,Nat.centralBinom,Nat.choose] at a b
  have hp : 0 < p := by linarith
  apply mul_left_cancel₀ hp.ne'
  linarith only [a,b]
lemma sign7 (lo : 0.49 ≤ p) (hi : p ≤ 0.5) :
    B (pay p) p 7 ≤ 0 := by
  rw [low7 lo hi]
  let x := 50 - 100*p
  have hx : 0 ≤ x := by unfold x; linarith
  have hX : x ≤ 1 := by unfold x; linarith
  have e : 572 * p^15 - 3685 * p^14 + 9251 * p^13 - 10108 * p^12 + 989 * p^11 + 8632 * p^10 - 7693 * p^9 + 1335 * p^8 + 1149 * p^7 - 434 * p^6 - 4 * p^5 - 3 * p^4 - 2 * p^3 - p^2 + 1 = (-572 * x^15 + 60500 * x^14 + 15290000 * x^13 - 1277750000 * x^12 - 186675000000 * x^11 + 11485625000000 * x^10 + 1310812500000000 * x^9 - 57867187500000000 * x^8 - 5737031250000000000 * x^7 + 181402343750000000000 * x^6 + 16154296875000000000000 * x^5 - 375517578125000000000000 * x^4 - 28649414062500000000000000 * x^3 + 394995117187500000000000000 * x^2 + 43942871093750000000000000000 * x - 61096191406250000000000000000) / 1000000000000000000000000000000 := by
    unfold x; ring
  rw [e]
  apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  have h : ∀ n : ℕ, 0 ≤ x^n := fun n => pow_nonneg hx n
  have g : ∀ n : ℕ, x^n ≤ 1 := fun n => pow_le_one₀ hx hX
  linarith only [h 15, g 14, g 13, h 12, h 11, g 10, g 9, h 8, h 7, g 6, g 5, h 4, h 3, g 2, g 1]

theorem identities (lo : 0.49 ≤ p) (hi : p ≤ 0.5) : Identities p (pay p) where
  a j hj := (formulas lo hi j (by omega)).2.1
  b j hj := (formulas lo hi j (by omega)).2.2
  jump j hj := (formulas lo hi j (by omega)).1
  small j hj hu := by
    interval_cases j
    · exact sign2 lo hi
    · exact sign3 lo hi
    · exact sign4 lo hi
    · exact sign5 lo hi
    · exact sign6 lo hi
    · exact sign7 lo hi

theorem stepAtCutoff {m : ℕ} (hm : 50 ≤ m) (lo : 0.49 ≤ p) (hi : p ≤ 0.5)
    (ev : ∀ j, 2 ≤ j → j < m → pay p (2*j) ≤ W (pay p) p (2*j))
    (tie : pay p (2*m) = W (pay p) p (2*m)) :
    W (pay p) p (2*(m+1)) < pay p (2*(m+1)) :=
  oneStep hm lo hi ev tie (gainBounds hm lo hi (identities lo hi))

#print axioms stepAtCutoff
end
end EvenProof
