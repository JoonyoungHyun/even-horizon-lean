import Extension.Leading
import Extension.Truncation
open Real Filter Topology MeasureTheory Set
noncomputable section
namespace Signed
lemma exp_quad {a : ℝ} (h : 0 ≤ a) : |(1-a)-exp (-a)| ≤ a^2 := by
  have e := add_one_le_exp (-a)
  have d := mul_le_mul_of_nonneg_right (add_one_le_exp a) (exp_pos (-a)).le
  rw [←exp_add,add_neg_cancel,exp_zero] at d
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left e h]
lemma approx_pow {a : ℝ} (h : 0 ≤ a) (u : a ≤ 1) {m : ℕ} (hm : 0 < m) :
    |(1-a/m)^m-exp (-a)| ≤ 1/m ∧ |(1-a/m)^(m-1)-exp (-a)| ≤ 2/m := by
  have mp : (0:ℝ)<m := by exact_mod_cast hm
  have one : (1:ℝ)≤m := by exact_mod_cast hm
  have p := div_nonneg h mp.le
  have b := div_le_one_of_le₀ (u.trans one) mp.le
  have l := sub_nonneg.mpr b
  have r := sub_le_self 1 p
  have e := powBound (by rw [abs_of_nonneg l];exact r : |1-a/m| ≤ 1)
    (by rw [abs_of_pos (exp_pos _),exp_le_one_iff];linarith : |exp (-(a/m))| ≤ 1) m
  rw [←exp_nat_mul,show (m:ℝ)* -(a/m) = -a by field_simp;ring] at e
  have v := e.trans (mul_le_mul_of_nonneg_left (exp_quad p) mp.le)
  have g : |(1-a/m)^m-exp (-a)| ≤ 1/m := by
    apply v.trans
    rw [show (m:ℝ)*(a/m)^2 = a^2/m by field_simp;ring]
    exact div_le_div_of_nonneg_right (pow_le_one₀ h u) mp.le
  refine ⟨g,?_⟩
  have j : (1-a/m)^(m-1) - exp (-a) =
      (1-a/m)^m-exp (-a) + (1-a/m)^(m-1)*(a/m) := by
    have t := pow_succ (1-a/m) (m-1)
    rw [Nat.sub_add_cancel hm] at t
    linarith
  rw [j]
  apply le_trans (abs_add_le _ _)
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg l _) p)]
  have s := mul_le_of_le_one_left p (pow_le_one₀ (n:=m-1) l r)
  apply le_trans (add_le_add g (s.trans (div_le_div_of_nonneg_right u mp.le)))
  exact le_of_eq (by ring)
def app (m : ℕ) (a : ℝ) := ∫ x in (0:ℝ)..1, (1-(a*x)^2/(m:ℝ))^(m-1)
lemma approx_int {m : ℕ} (hm : 0 < m) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    |app m a - gauss a| ≤ 2/m := by
  let f := fun x : ℝ => (1-(a*x)^2/(m:ℝ))^(m-1)
  let g := fun x : ℝ => exp (-(a*x)^2)
  have fi := (show Continuous f by unfold f;fun_prop).intervalIntegrable (μ:=volume) 0 1
  have gi := (show Continuous g by unfold g;fun_prop).intervalIntegrable (μ:=volume) 0 1
  have b (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : |f x-g x| ≤ 2/m :=
    (approx_pow (sq_nonneg _) (pow_le_one₀ (mul_nonneg ha.1 hx.1)
      (mul_le_one₀ ha.2 hx.1 hx.2)) hm).2
  have z := intervalIntegral.integral_mono_on zero_le_one (fi.sub gi).abs
    (intervalIntegrable_const (c:=(2:ℝ)/m)) b
  rw [intervalIntegral.integral_const,sub_zero,one_smul] at z
  change |(∫ x in (0:ℝ)..1, f x) - (∫ x in (0:ℝ)..1, g x)| ≤ 2/m
  rw [←intervalIntegral.integral_sub fi gi]
  exact (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans z
#print axioms approx_int
end Signed
