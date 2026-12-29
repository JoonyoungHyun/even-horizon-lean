import Extension.Estimate
open Finset Filter Topology
noncomputable section
namespace Signed
def index (n : ℕ) := (Finset.range n) ×ˢ (Finset.range n)
def cut (n : ℕ) (c : IJ → ℝ) (q g : ℝ) := ∑ i ∈ index n, c i * term q g i
lemma generalTerm {q g : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1/10) (hg : 0 ≤ g) (hv : g ≤ q^2)
    {n : ℕ} {i : IJ} (hn : i ∉ index n) :
    term q g i ≤ (10*q)^(n+1) * term (1/10) (1/100) i := by
  obtain ⟨i,j⟩ := i
  simp [index] at hn
  have h : n+1 ≤ (i+1)+2*j := by omega
  have b := pow_le_pow_of_le_one (by positivity : 0 ≤ 10*q) (by linarith) h
  unfold term
  dsimp only
  calc
    _ ≤ q^(i+1)*(q^2)^j := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg hv j) (by positivity)
    _ = (10*q)^((i+1)+2*j) * ((1/10:ℝ)^(i+1)*(1/100:ℝ)^j) := by
      rw [pow_add (10*q),pow_mul (10*q), mul_mul_mul_comm ((10*q)^(i+1)),←mul_pow,←mul_pow,
        show 10*q*(1/10) = q by ring,show (10*q)^2*(1/100) = q^2 by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_right b (by positivity)
lemma truncate (n : ℕ) {q g y : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1/10) (hg : 0 ≤ g) (hv : g ≤ q^2)
    {c : IJ → ℝ} (hc : Small c) (h : HasSum (fun i => c i * term q g i) y) :
    |y - cut n c q g| ≤ (10*q)^(n+1) * major c := by
  let f (i : IJ) := if i ∈ index n then c i * term q g i else 0
  have a : HasSum f (∑ i ∈ index n, f i) := hasSum_sum_of_ne_finset_zero
    (fun i hi => if_neg hi)
  have e : (∑ i ∈ index n, f i) = cut n c q g := Finset.sum_congr rfl (fun i hi => if_pos hi)
  rw [←e]
  have z := h.sub a
  have s := (absolute (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num)
    (by norm_num : (0:ℝ) ≤ 1/100) (by norm_num) hc).hasSum.mul_left ((10*q)^(n+1))
  have b (i : IJ) : |c i * term q g i - f i| ≤ (10*q)^(n+1) * (|c i| * term (1/10) (1/100) i) := by
    unfold f
    split
    · rw [sub_self,abs_zero]
      unfold term;positivity
    next hi =>
      rw [sub_zero,abs_mul,abs_of_nonneg (by unfold term;positivity : 0 ≤ term q g i),mul_left_comm]
      exact mul_le_mul_of_nonneg_left (generalTerm hq hu hg hv hi) (abs_nonneg _)
  rw [abs_le]
  exact ⟨hasSum_le (fun i => (abs_le.mp (b i)).1) s.neg z,hasSum_le (fun i => (abs_le.mp (b i)).2) z s⟩
lemma powBound {g h : ℝ} (a : |g| ≤ 1) (b : |h| ≤ 1) (n : ℕ) :
    |g^n-h^n| ≤ n*|g-h| := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,show g^n*g-h^n*h = g^n*(g-h)+(g^n-h^n)*h by ring]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_mul,abs_pow]
    push_cast
    linarith only [ih,mul_le_of_le_one_left (abs_nonneg (g-h)) (pow_le_one₀ (n:=n) (abs_nonneg _) a),
      mul_le_of_le_one_right (abs_nonneg (g^n-h^n)) b]
def lip (n : ℕ) (c : IJ → ℝ) := ∑ i ∈ index n, |c i| * i.2
lemma cut_lip (n : ℕ) (c : IJ → ℝ) {q g h : ℝ} (a : |g| ≤ 1) (b : |h| ≤ 1) (l : |q| ≤ 1) :
    |cut n c q g-cut n c q h| ≤ lip n c * |g-h| := by
  rw [cut,cut,lip,←sum_sub_distrib,sum_mul]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro i _
  unfold term
  rw [←mul_sub,←mul_sub,abs_mul,abs_mul,abs_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) l)).trans (powBound a b _)
#print axioms truncate
end Signed
