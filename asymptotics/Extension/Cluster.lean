import Extension.Gauss
import Extension.Compact
open Real Filter Topology MeasureTheory Set
noncomputable section
namespace Signed
lemma y_sq (e : ℕ) {m : ℕ} (hm : 0 < m) (x : ℝ) :
    (y e m*x)^2/(m:ℝ) = (x*bias (prob e m))^2 := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [y,mul_pow,mul_pow,sq_sqrt mp.le]
  field_simp
  ring
lemma scaledV (e : ℕ) {m : ℕ} (hm : 0 < m) :
    maj (prob e m) m = 1/2 + U m * y e m *
      (∫ x in (0:ℝ)..1, (1-(y e m*x)^2/(m:ℝ))^(m-1)) := by
  simp_rw [y_sq e hm]
  have e1 := intervalIntegral.mul_integral_comp_mul_right (a:=0) (b:=1)
    (f:=fun x : ℝ => (1-x^2)^(m-1)) (c:=bias (prob e m))
  rw [zero_mul,one_mul] at e1
  rw [majority,Vint,I,←e1,U,y]
  have q := sq_sqrt (Nat.cast_nonneg (α:=ℝ) m)
  linear_combination -(beta m*bias (prob e m)*
    (∫ x in (0:ℝ)..1, (1-(x*bias (prob e m))^2)^(m-1))) * q
def probLimit (x : ℝ) := 1/2 + u*x*gauss x
def equation (x : ℝ) := x*(5-probLimit x) - (1/2)*u*exp (-x^2)
theorem cluster {e : ℕ} (he : e ≤ 1) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {x : ℝ} (hx : Tendsto (y e ∘ n) atTop (𝓝 x)) : equation x = 0 := by
  have v : Tendsto (fun k => maj (prob e (n k)) (n k)) atTop (𝓝 (probLimit x)) := by
    apply ((((U_lim.comp hn).mul hx).mul (integratedLimit hn hx)).const_add (1/2)).congr'
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with k hk
    exact (scaledV e hk).symm
  have c : ContinuousAt (fun z : ℝ × ℝ => mix z.1 z.2) (1/2,probLimit x) := by
    unfold mix da db;fun_prop (disch:=norm_num)
  have l := hx.mul (c.tendsto.comp (((p_lim he).comp hn).prodMk_nhds v))
  have r := (((R_lim he).comp hn).mul (U_lim.comp hn)).mul (normalLimit hn (hx.pow 2))
  have q : mix (1/2) (probLimit x) = 5-probLimit x := by unfold mix da db;ring
  unfold equation
  rw [←q,sub_eq_zero]
  apply tendsto_nhds_unique l
  apply r.congr'
  filter_upwards [hn.eventually (eventually_ge_atTop 50)] with k hk
  have j := y_sq e (by omega : 0 < n k) 1
  simp only [one_mul,mul_one] at j
  simp only [Function.comp_def,j]
  exact (scaledEq he hk).symm
#print axioms cluster
end Signed
