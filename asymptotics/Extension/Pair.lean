import Extension.ResidualGap
import Extension.GainRatio
import Extension.Horizon
open Filter Topology Real EvenProof
noncomputable section
namespace Signed
lemma Jform {m e : ℕ} (he : e ≤ 1) (hm : 50 ≤ m) :
    J e m = U m * E e m * (B (pay (prob e m)) (prob e m) m / mass (prob e m) m) := by
  obtain ⟨l,h⟩ := p_bounds he hm
  rw [J,scaledEq he hm,regular_eq _ (m:ℝ) (by exact_mod_cast (by omega : 0 < m)),
    (gains l (by linarith) m (by omega)).2,add_div,mul_div_cancel_left₀ _ (mass_pos l h m).ne',R,E]
  ring
lemma Jlimit {x : ℝ} (v : Tendsto (y 0) atTop (𝓝 x)) :
    Tendsto (fun m : ℕ => (m:ℝ)*(J 0 m-J 1 m)) atTop (𝓝 (u*exp (-x^2)*(102/91))) := by
  have a := (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.const_add 1
  have t := ((U_lim.mul (eLimit v)).mul gainRatio).div a (by norm_num)
  rw [add_zero,div_one] at t
  apply t.congr'
  filter_upwards [eventually_ge_atTop 50] with m hm
  have p : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have q := cpos (ph hm).1 (ph hm).2 m
  rw [Jform (by decide : 0 ≤ 1) hm,Jform le_rfl hm,show prob 1 m=cutoff (2*m+1) by rfl,
    (oddExact hm).2,zero_div,mul_zero,sub_zero]
  change U m*E 0 m*(shortB m/C (pe m) m)/(1+(m:ℝ)⁻¹) =
    (m:ℝ)*(U m*E 0 m*(shortB m/mass (pe m) m))
  rw [mass]
  field_simp
  ring
theorem parityGap {x : ℝ} (h : equation x = 0)
    (v : ∀ e : ℕ, e ≤ 1 → Tendsto (y e) atTop (𝓝 x)) :
    Tendsto (fun m : ℕ => (m:ℝ)*(y 0 m-y 1 m)) atTop (𝓝 (204*x/91)) := by
  obtain ⟨g,l,s⟩ := (gapJ v).2
  have r : x*(5-probLimit x)=1/2*u*exp (-x^2) := sub_eq_zero.mp h
  have d : 5-probLimit x ≠ 0 := by
    intro q
    rw [q,mul_zero] at r
    exact (show 0 < 1/2*u*exp (-x^2) from mul_pos (mul_pos (by norm_num) upos) (exp_pos _)).ne r
  have t := (Jlimit (v 0 (by decide))).div l d
  rw [show u*exp (-x^2)*(102/91)/(5-probLimit x)=204*x/91 by
    rw [div_eq_iff d];linear_combination -(204/91)*r] at t
  apply t.congr'
  filter_upwards [s,l.eventually (isOpen_ne.mem_nhds d)] with m i j
  rw [Pi.div_apply,div_eq_iff j,i]
  ring
#print axioms parityGap
end Signed
