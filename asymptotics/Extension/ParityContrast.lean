import Extension.Pair
open Filter Topology Real
noncomputable section
namespace Signed
lemma shift : Tendsto (fun m : ℕ => √(2*(m:ℝ))*(√(2*m+1)-√(2*m))) atTop (𝓝 (1/2)) := by
  have a := ((tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.div_const 2).const_add 1
  have b := (a.sqrt.add_const 1).inv₀ (by norm_num)
  norm_num at b
  apply b.congr'
  filter_upwards [eventually_gt_atTop 0] with m h
  have p : (0:ℝ) < m := by exact_mod_cast h
  have r : 1+(m:ℝ)⁻¹/2 = (2*m+1)/(2*(m:ℝ)) := by field_simp;ring
  rw [r,sqrt_div (by positivity),inv_eq_iff_eq_inv]
  have eq : (√(2*(m:ℝ)+1)-√(2*m))*(√(2*m+1)+√(2*m))=1 := by
    nlinarith [sq_sqrt (show 0 ≤ 2*(m:ℝ)+1 by positivity),sq_sqrt (show 0 ≤ 2*(m:ℝ) by positivity)]
  apply eq_inv_of_mul_eq_one_left
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 2)] at eq
  field_simp
  linear_combination √2*√(m:ℝ)*eq
theorem parityContrast :
    ∃ C : ℝ, 0 < C ∧ phi (2*C) = C*(10-2*Phi (2*C)) ∧
    Tendsto (fun m : ℕ => √(2*(m:ℝ))*(residual C (2*m)-residual C (2*m+1)))
      atTop (𝓝 (725*C/182)) := by
  obtain ⟨x,hx,h,v⟩ := scaledLimit
  refine ⟨x/√2,div_pos hx.1 (by positivity),?_,?_⟩
  · rw [phi_eq,Phi_eq]
    unfold equation at h
    field_simp
    linarith
  have b := (((parityGap h v).const_mul (√2)).sub ((v 1 le_rfl).const_mul (√2/2))).add
    (shift.mul_const (x/√2))
  rw [show √2*(204*x/91)-√2/2*x+1/2*(x/√2) = 725*(x/√2)/182 by
    rw [show x/√2=√2*x/2 by rw [div_eq_div_iff (by positivity) (by norm_num)];linear_combination -x*sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring] at b
  apply b.congr'
  filter_upwards with m
  unfold residual y prob bias
  push_cast
  rw [Nat.add_zero,sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  ring
#print axioms parityContrast
end Signed
