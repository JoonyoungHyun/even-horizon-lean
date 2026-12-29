import Extension.Simple
open Complex Metric Set Filter Topology
noncomputable section
namespace Signed
def cc (R : ℝ) (f : ℂ → ℂ) (i : ℕ) := (cauchyPowerSeries f 0 R).coeff i
lemma ccBound {R B : ℝ} {f : ℂ → ℂ} (p : 0 < R)
    (h : ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ B) (i : ℕ) :
    ‖cc R f i‖ ≤ B*R⁻¹^i := by
  have q := circleIntegral.norm_integral_le_of_norm_le_const (f:=fun z : ℂ =>
    ((1:ℂ)/(z-0))^i • (z-0)⁻¹ • f z) (C:=R⁻¹^i*(R⁻¹*B)) (c:=0) p.le (by
      intro z hz
      rw [mem_sphere,dist_zero_right] at hz
      simp only [sub_zero,one_div,norm_smul,norm_pow,norm_inv,hz]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h z hz) (by positivity)) (by positivity))
  change ‖cauchyPowerSeries f 0 R i (fun _ => (1:ℂ))‖ ≤ _
  rw [cauchyPowerSeries_apply,norm_smul,norm_inv,norm_mul,norm_mul,norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,norm_ofNat]
  apply le_trans (mul_le_mul_of_nonneg_left q (by positivity))
  exact le_of_eq (by field_simp;ring)
lemma ccSum {R : ℝ} {f : ℂ → ℂ} (p : 0 < R)
    (d : DifferentiableOn ℂ f (closedBall 0 R)) {x : ℝ} (u : 0 ≤ x) (l : x < R) :
    HasSum (fun i => (cc R f i).re*x^i) (f x).re := by
  let r : NNReal := ⟨R,p.le⟩
  have h := d.hasFPowerSeriesOnBall (R:=r) (show 0 < r from p)
  have b : (x:ℂ) ∈ EMetric.ball (0:ℂ) r := by
    rw [Metric.emetric_ball_nnreal,mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg u]
    exact l
  have a := Complex.hasSum_re (h.hasSum b)
  rw [zero_add] at a
  apply a.congr_fun
  intro n
  rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul,mul_comm,←ofReal_pow,mul_re,
    ofReal_re,ofReal_im,zero_mul,sub_zero]
  rfl
#print axioms ccSum
end Signed
