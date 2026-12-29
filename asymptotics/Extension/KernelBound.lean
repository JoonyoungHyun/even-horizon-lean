import Extension.RegularDensity
open Real Filter Topology Set MeasureTheory
noncomputable section
namespace Signed
lemma convBound {f : ℝ → ℝ} {a s B : ℝ} (p : 0 < a) (h : 0 < s) (b : 0 < B)
    (pos : ∀ z, 0 ≤ f z) (zero : ∀ z ≤ 0, f z = 0) (u : ∀ z > 0, f z ≤ B * power a z) :
    conv f L s ≤ B/4*power (a+1) s := by
  let g := fun z : ℝ => B/4*(z^(a-1)/Gamma a)
  have gp := Gamma_pos_of_pos p
  have eq : (∫ z, (Ioc (0:ℝ) s).indicator g z) = B/4*power (a+1) s := by
    rw [integral_indicator measurableSet_Ioc,←intervalIntegral.integral_of_le h.le]
    unfold g
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_div,
      integral_rpow (Or.inl (by linarith : -1 < a-1)),sub_add_cancel,zero_rpow p.ne',sub_zero,
      power,indicator_of_mem (mem_Ioi.mpr h),add_sub_cancel_right,Gamma_add_one p.ne']
    field_simp
  have inte : Integrable ((Ioc (0:ℝ) s).indicator g) := by
    by_contra hn
    rw [integral_undef hn,power,indicator_of_mem (mem_Ioi.mpr h),add_sub_cancel_right,
      Gamma_add_one p.ne'] at eq
    exact (show 0 < B/4*(s^a/(a*Gamma a)) by positivity).ne eq
  rw [←eq]
  change (∫ z : ℝ, f z*L (s-z)) ≤ _
  refine integral_mono_of_nonneg ?_ inte ?_
  · filter_upwards with z
    exact mul_nonneg (pos z) (L_bounds _).1
  · filter_upwards with z
    by_cases j : 0 < z
    · by_cases k : z ≤ s
      · rw [indicator_of_mem (show z ∈ Ioc (0:ℝ) s from ⟨j,k⟩)]
        have r : L (s-z) ≤ 1/4 := by
          by_cases t : 0 < s-z
          · simpa [power,t] using (L_bounds (s-z)).2
          · norm_num [L,t]
        have t := mul_le_mul (u z j) r (L_bounds _).1 ((pos z).trans (u z j))
        rw [power,indicator_of_mem (mem_Ioi.mpr j)] at t
        unfold g
        linarith
      · simp [k,L,show ¬0 < s-z by linarith]
    · simp [zero z (le_of_not_gt j),j]
lemma kernelBound (i j : ℕ) {s : ℝ} (p : 0 < s) :
    K i j s ≤ (1/4:ℝ)^j*power (((i:ℝ)+1)/2+j) s := by
  induction j generalizing s with
  | zero => simp [K]
  | succ j ih =>
    have h := basis (by norm_num : (0:ℝ) < 1) i j
    rw [K,pow_succ,Nat.cast_succ,←add_assoc,←div_eq_mul_one_div]
    exact convBound (by positivity) p (by positivity) h.pos h.zero (fun _ h => ih h)
#print axioms kernelBound
end Signed
