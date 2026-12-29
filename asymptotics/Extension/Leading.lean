import Extension.FirstOrder
open Real Filter Topology MeasureTheory Set
noncomputable section
namespace Signed
def phi (x : ℝ) := exp (-x^2/2)/√(2*π)
def Phi (x : ℝ) := 1/2 + ∫ t in (0:ℝ)..x, phi t
lemma phi_eq (x : ℝ) : phi (2*(x/√2)) = exp (-x^2)*u/√2 := by
  rw [phi,u,sqrt_div (by norm_num),sqrt_one,sqrt_mul (by norm_num)]
  rw [show -(2*(x/√2))^2/2 = -x^2 by rw [mul_pow,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)];ring]
  field_simp
  ring
lemma Phi_eq (x : ℝ) : Phi (2*(x/√2)) = probLimit x := by
  have s := intervalIntegral.mul_integral_comp_mul_left (f:=phi) (c:=2*(x/√2)) (a:=0) (b:=1)
  rw [mul_zero,mul_one] at s
  have j (t : ℝ) : phi (2*(x/√2)*t) = (u/√2)*exp (-(x*t)^2) := by
    rw [show 2*(x/√2)*t = 2*(x*t/√2) by ring, phi_eq]
    ring
  rw [Phi,←s,probLimit,gauss]
  simp_rw [j]
  rw [intervalIntegral.integral_const_mul]
  have e : 2*(x/√2)*(u/√2) = u*x := by
    rw [←mul_div_assoc 2 x,div_mul_div_comm,←sq,sq_sqrt (by norm_num)]
    ring
  rw [←mul_assoc,e]
theorem cutoffFirst :
    ∃ C : ℝ, 0 < C ∧ phi (2*C) = C*(10-2*Phi (2*C)) ∧
    Tendsto (fun n : ℕ => √(n:ℝ)*(1/2-EvenProof.cutoff n)) atTop (𝓝 C) := by
  obtain ⟨x,hx,e,v⟩ := firstOrder
  refine ⟨x/√2,div_pos hx.1 (by positivity),?_,?_⟩
  · rw [phi_eq,Phi_eq]
    unfold equation at e
    field_simp
    linarith
  · have t : Tendsto (fun n : ℕ => n/2) atTop atTop := by
      apply tendsto_atTop.2
      intro k
      filter_upwards [eventually_ge_atTop (2*k)] with n hn
      omega
    apply tendsto_def.mpr
    intro S hs
    filter_upwards [tendsto_def.mp ((v 0 (by decide)).comp t) S hs,tendsto_def.mp ((v 1 le_rfl).comp t) S hs] with n a b
    simp only [mem_preimage,Function.comp_apply,Failure.deficit] at a b ⊢
    rcases (show 2*(n/2)+0=n ∨ 2*(n/2)+1=n by omega) with h|h
    · rw [h] at a;exact a
    · rw [h] at b;exact b
#print axioms cutoffFirst
end Signed
