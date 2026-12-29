import Extension.Kernels
open Real Filter Topology
noncomputable section
namespace Signed
def headSet : Finset IJ := {(0,0),(1,0),(2,0),(0,1)}
def major (c : IJ → ℝ) := ∑' n, |c n| * term (1/10) (1/100) n
lemma termBound {q g : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1/10) (hg : 0 ≤ g) (hv : g ≤ q^2)
    {n : IJ} (hn : n ∉ headSet) :
    term q g n ≤ (10*q)^4 * term (1/10) (1/100) n := by
  obtain ⟨i,j⟩ := n
  simp [headSet] at hn
  have h : 4 ≤ (i+1)+2*j := by omega
  have b := pow_le_pow_of_le_one (by positivity : 0 ≤ 10*q) (by linarith) h
  unfold term
  dsimp only
  calc
    _ ≤ q^(i+1)*(q^2)^j := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg hv j) (by positivity)
    _ = (10*q)^((i+1)+2*j) * ((1/10:ℝ)^(i+1)*(1/100:ℝ)^j) := by
      rw [pow_add (10*q),pow_mul (10*q), mul_mul_mul_comm ((10*q)^(i+1)),←mul_pow,←mul_pow,
        show 10*q*(1/10) = q by ring,show (10*q)^2*(1/100) = q^2 by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_right b (by positivity)

lemma tail3 {q g y : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1/10) (hg : 0 ≤ g) (hv : g ≤ q^2)
    {c : IJ → ℝ} (hc : Small c) (h : HasSum (fun n => c n * term q g n) y) :
    |y - (c (0,0)*q + c (1,0)*q^2 + c (2,0)*q^3 + c (0,1)*q*g)| ≤
      (10*q)^4 * major c := by
  let f (n : IJ) := if n ∈ headSet then c n * term q g n else 0
  have a : HasSum f (∑ n ∈ headSet, f n) := hasSum_sum_of_ne_finset_zero
    (fun n hn => if_neg hn)
  have e : (∑ n ∈ headSet, f n) =
      c (0,0)*q + c (1,0)*q^2 + c (2,0)*q^3 + c (0,1)*q*g := by
    rw [headSet,Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_insert (by decide),Finset.sum_singleton]
    simp [f,headSet,term]
    ring
  rw [←e]
  have z := h.sub a
  have s := (absolute (by norm_num : (0:ℝ) ≤ 1/10) (by norm_num)
    (by norm_num : (0:ℝ) ≤ 1/100) (by norm_num) hc).hasSum.mul_left ((10*q)^4)
  have b (n : IJ) : |c n * term q g n - f n| ≤ (10*q)^4 * (|c n| * term (1/10) (1/100) n) := by
    unfold f
    split
    · rw [sub_self,abs_zero]
      unfold term;positivity
    next hn =>
      rw [sub_zero,abs_mul,abs_of_nonneg (by unfold term;positivity : 0 ≤ term q g n),mul_left_comm]
      exact mul_le_mul_of_nonneg_left (termBound hq hu hg hv hn) (abs_nonneg _)
  rw [abs_le]
  exact ⟨hasSum_le (fun n => (abs_le.mp (b n)).1) s.neg z,
    hasSum_le (fun n => (abs_le.mp (b n)).2) z s⟩
#print axioms tail3
end Signed
