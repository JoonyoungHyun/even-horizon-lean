import Extension.Results
open Finset
namespace Signed
def S : ℤ := 10^65
def D : ℤ := 10^18
def weight (mode i : ℕ) : ℤ := if mode = 0 then 1 else if mode = 1 then -1 else -(i:ℤ)
def step (l r z : ℤ) := ((if z < 0 then r else l)*z)/D
def lower (mode : ℕ) (l r : ℤ) : ℕ → List ℤ → ℤ
  | _, [] => 0
  | i, b::bs => weight mode i*b - |weight mode i| + step l r (lower mode l r (i+1) bs)
def Fits (a : ℕ → ℝ) (bs : List ℤ) := ∀ j : ℕ, j < bs.length →
    |(S:ℝ)*a j - (bs[j]?.getD 0 : ℤ)| ≤ 1
lemma step_le {l r z : ℤ} {w : ℝ} (h : (l:ℝ) ≤ D*w) (k : (D:ℝ)*w ≤ r) :
    (step l r z : ℝ) ≤ w*z := by
  have d : 0 < D := by unfold D;norm_num
  have u := Int.ediv_mul_le ((if z < 0 then r else l)*z) d.ne'
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < D by exact_mod_cast d)
  rw [←mul_assoc]
  apply le_trans (b:=(((if z < 0 then r else l)*z : ℤ):ℝ))
  · rw [mul_comm];exact_mod_cast u
  · split
    next t => push_cast;exact mul_le_mul_of_nonpos_right k (by exact_mod_cast t.le)
    next t => push_cast;exact mul_le_mul_of_nonneg_right h (by exact_mod_cast le_of_not_gt t)
lemma horner {a : ℕ → ℝ} {l r : ℤ} {w : ℝ} (mode : ℕ) (h : (l:ℝ) ≤ D*w)
    (k : (D:ℝ)*w ≤ r) (p : 0 ≤ w) (bs : List ℤ) (i : ℕ)
    (b : ∀ j : ℕ, j < bs.length → |(S:ℝ)*a (i+j) - (bs[j]?.getD 0 : ℤ)| ≤ 1) :
    (lower mode l r i bs : ℝ) ≤ (S:ℝ)*∑ j ∈ Finset.range bs.length, (weight mode (i+j):ℝ)*a (i+j)*w^j := by
  induction bs generalizing i with
  | nil => simp [lower]
  | cons x xs ih =>
    have c := b 0 (by simp)
    simp only [List.getElem?_cons_zero,Option.getD_some,Nat.add_zero] at c
    have u := ih (i+1) (by
      intro j hj
      simpa only [List.getElem?_cons_succ,show i+(j+1)=i+1+j by omega] using b (j+1) (by simp [hj]))
    have e := (step_le (z:=lower mode l r (i+1) xs) h k).trans (mul_le_mul_of_nonneg_left u p)
    have f := (abs_le.mp ((show |(weight mode i:ℝ)*((S:ℝ)*a i-x)| ≤ |(weight mode i:ℝ)| by
      rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) c))).1
    rw [lower,List.length_cons,sum_range_succ']
    push_cast
    simp only [Nat.add_zero,pow_zero,mul_one,pow_succ,←mul_assoc,←sum_mul]
    have eq : (∑ j ∈ Finset.range xs.length, (weight mode (i+(j+1)):ℝ)*a (i+(j+1))*w^j) =
        ∑ j ∈ Finset.range xs.length, (weight mode (i+1+j):ℝ)*a (i+1+j)*w^j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [show i+(j+1)=i+1+j by omega]
    rw [eq]
    linarith
#print axioms horner
end Signed
