import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Floor.Ring
noncomputable section
open MeasureTheory
namespace Failure

def signed (d : ℕ) (a : ℕ → ℝ) : ℕ → ℕ → ℝ
 | 0,m => a m
 | k+1,m => signed d a k m - signed d a k (m+d)

theorem transform {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a : ℕ → ℝ} {X f : α → ℝ} {M : ℕ}
    (ha : ∀ m ≥ M, a m = ∫ s, X s ^ m * f s ∂μ)
    (d : ℕ)
    (hi : ∀ m ≥ M, ∀ k : ℕ, Integrable (fun s => X s ^ m * f s * (1-X s^d)^k) μ)
    (k m : ℕ) (hm : M ≤ m) :
    signed d a k m = ∫ s, X s ^ m * f s * (1-X s^d)^k ∂μ := by
  induction k generalizing m with
  | zero => simpa [signed] using ha m hm
  | succ k ih =>
    have hm' := le_trans hm (Nat.le_add_right m d)
    rw [signed,ih m hm,ih (m+d) hm',←integral_sub (hi m hm k) (hi (m+d) hm' k)]
    apply integral_congr_ae
    filter_upwards with s
    simp only [pow_add,pow_succ]
    ring

theorem first {u : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ y : ℝ, 0 ≤ y → y ≤ x → 0 ≤ u y)
    (r : ∀ y : ℝ, x < y → y ≤ x+1 → u y < 0) :
    u (↑(⌊x⌋₊+1 : ℕ)) < 0 ∧ ∀ j : ℕ, j < ⌊x⌋₊+1 → 0 ≤ u j := by
  constructor
  · push_cast
    exact r _ (Nat.lt_floor_add_one x) (by linarith [Nat.floor_le hx])
  · intro j hj
    exact h _ (Nat.cast_nonneg j) (le_trans (Nat.cast_le.mpr (Nat.le_of_lt_succ hj)) (Nat.floor_le hx))

theorem rate {s d : ℝ} (hd : 0 < d) :
    Real.log (1+d*((Real.exp (d*s)-1)/d)) = d*s := by
  rw [mul_div_cancel₀ _ hd.ne',add_sub_cancel,Real.log_exp]

theorem implicit {x p h b : ℝ} (hx : 0 < x) (hp : 0 < p)
    (he : x^2*(-p+(1-x)*h/2)-x^2*p*b=0) :
    b = -1+(1-x)*h/(2*p) := by
  field_simp
  apply mul_left_cancel₀ (pow_ne_zero 2 hx.ne')
  linarith
theorem jump {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (j : ℕ)
    (h₁ : (j:ℝ) < y-x) (h₂ : y-x < j+1) :
    ⌊y⌋₊+1 = ⌊x⌋₊+1+j ∨ ⌊y⌋₊+1 = ⌊x⌋₊+1+j+1 := by
  have a : (⌊x⌋₊ : ℝ) + j ≤ ⌊y⌋₊ := by
    rw [← Nat.cast_add, Nat.cast_le, Nat.le_floor_iff hy]
    push_cast
    linarith [Nat.floor_le hx]
  have b : (⌊y⌋₊ : ℝ) < (⌊x⌋₊ : ℝ)+j+2 := by
    linarith [Nat.floor_le hy, Nat.lt_floor_add_one x]
  have aa : ⌊x⌋₊ + j ≤ ⌊y⌋₊ := by exact_mod_cast a
  have bb : ⌊y⌋₊ < ⌊x⌋₊+j+2 := by exact_mod_cast b
  omega

theorem earlier {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : α → ℝ} {c : ℝ} (hc : 0 < c)
    (hp : Integrable p μ) (hq : Integrable q μ)
    (hs : ∀ x, c*q x ≤ p x) (h : 0 < ∫ x, q x ∂μ) :
    0 < ∫ x, p x ∂μ := by
  have he := integral_mono (hq.const_mul c) hp hs
  rw [integral_const_mul] at he
  exact lt_of_lt_of_le (mul_pos hc h) he
end Failure
#print axioms Failure.jump
#print axioms Failure.earlier
#print axioms Failure.transform
#print axioms Failure.first
#print axioms Failure.rate
#print axioms Failure.implicit
