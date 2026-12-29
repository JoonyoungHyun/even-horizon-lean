import Extension.SmallRate
open Real Filter Topology
noncomputable section
namespace Signed
variable {e : ℕ} {x : ℝ}
lemma vLimit (hx : Tendsto (y e) atTop (𝓝 x)) :
    Tendsto (fun m => maj (prob e m) m) atTop (𝓝 (probLimit x)) := by
  apply (((U_lim.mul hx).mul (integratedLimit tendsto_id hx)).const_add (1/2)).congr'
  filter_upwards [eventually_gt_atTop 0] with m h
  exact (scaledV e h).symm
lemma vRate (he : e ≤ 1) (hx : Tendsto (y e) atTop (𝓝 x)) :
    Tendsto (fun m : ℕ => √(m:ℝ)*(maj (prob e m) m-probLimit (y e m))) atTop (𝓝 0) := by
  have z := ((U_rate.mul hx).mul (integratedLimit tendsto_id hx)).add
    ((hx.const_mul u).mul (app_rate he))
  simp only [zero_mul,mul_zero,add_zero] at z
  apply z.congr'
  filter_upwards [eventually_gt_atTop 0] with m h
  rw [scaledV e h,probLimit]
  simp only [id_eq,app]
  ring
lemma eLimit (hx : Tendsto (y e) atTop (𝓝 x)) :
    Tendsto (E e) atTop (𝓝 (exp (-x^2))) := by
  apply (normalLimit tendsto_id (hx.pow 2)).congr'
  filter_upwards [eventually_gt_atTop 0] with m h
  have j := y_sq e h 1
  simp only [mul_one,one_mul] at j
  simp only [id_eq,j,E]
lemma productRate (he : e ≤ 1) (hx : Tendsto (y e) atTop (𝓝 x)) :
    Tendsto (fun m : ℕ => √(m:ℝ)*(U m*E e m-u*exp (-(y e m)^2))) atTop (𝓝 0) := by
  have z := (U_rate.mul (eLimit hx)).add ((E_rate he).const_mul u)
  simp only [zero_mul,mul_zero,add_zero] at z
  exact z.congr (fun _ => by ring)
#print axioms vRate
end Signed
