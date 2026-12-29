import Extension.Taylor
open MeasureTheory Real Filter Topology Set Finset
noncomputable section
namespace Signed
lemma moment {m : ℝ} (hm : 0 < m) (n : ℕ) :
    IntegrableOn (fun x : ℝ => exp (-m*x)*x^n) (Ioi 0) ∧
    (∫ x in Ioi (0:ℝ), exp (-m*x)*x^n) = (m⁻¹)^(n+1) * Gamma (n+1) := by
  have e := integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0:ℝ)<1)
    (by linarith [Nat.cast_nonneg (α:=ℝ) n] : -1 < (n:ℝ)) hm
  simp only [Real.rpow_one,Real.rpow_natCast,div_one,mul_one,Real.rpow_neg hm.le,
    show (n:ℝ)+1=((n+1:ℕ):ℝ) by push_cast;rfl,inv_pow] at e
  have t : (∫ x in Ioi (0:ℝ), exp (-m*x)*x^n) = (m⁻¹)^(n+1)*Gamma (n+1) := by
    rw [inv_pow]
    push_cast at e
    simp_rw [mul_comm (exp _)]
    exact e
  refine ⟨?_,t⟩
  by_contra h
  rw [integral_undef h] at t
  exact (mul_pos (by positivity) (Gamma_pos_of_pos (by positivity))).ne t
lemma watson :
    ∃ a : ℕ → ℝ, ∀ n : ℕ, ∃ B : ℝ, ∀ m > (0:ℝ),
      |corr m - m⁻¹ * poly a n m⁻¹| ≤ B * (m⁻¹)^(n+1) := by
  obtain ⟨c,h⟩ := taylorL
  refine ⟨fun i => c i * Gamma (i+1),?_⟩
  intro n
  obtain ⟨C,_,t⟩ := h n
  refine ⟨C*Gamma (n+1),?_⟩
  intro m hm
  let f (i : ℕ) (s : ℝ) := exp (-m*s)*s^i*c i
  let P (s : ℝ) := ∑ i ∈ Finset.range n, f i s
  have fi (i : ℕ) : IntegrableOn (f i) (Ioi 0) := (moment hm i).1.mul_const _
  have pi : IntegrableOn P (Ioi 0) := integrable_finset_sum _ (fun i _ => fi i)
  have pe : (∫ s in Ioi 0, P s) = m⁻¹ * poly (fun i => c i * Gamma (i+1)) n m⁻¹ := by
    unfold P poly
    rw [integral_finset_sum _ (fun i _ => fi i),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold f
    rw [integral_mul_const,(moment hm i).2,pow_succ]
    ring
  have a := (corrLap hm).1.int
  rw [corr_restrict,←pe,←integral_sub a.integrableOn pi]
  apply le_trans abs_integral_le_integral_abs
  have cmp : (∫ s in Ioi 0, |tilt m L s - P s|) ≤ ∫ s in Ioi (0:ℝ), C*(exp (-m*s)*s^n) := by
    apply integral_mono_ae (a.integrableOn.sub pi).abs ((moment hm n).1.const_mul C)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have e : P s = exp (-m*s)*poly c n s := by
      unfold P f poly
      rw [Finset.mul_sum]
      simp only [mul_assoc]
    change |tilt m L s - P s| ≤ C*(exp (-m*s)*s^n)
    rw [tilt,e,←mul_sub,abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (t s hs) (exp_pos _).le).trans_eq (by ring)
  rw [integral_const_mul,(moment hm n).2] at cmp
  exact cmp.trans_eq (by ring)
#print axioms watson
end Signed
