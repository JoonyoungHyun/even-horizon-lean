import Extension.MeanGap
import Extension.RegularGap
open Filter Topology Real MeasureTheory
noncomputable section
namespace Signed
variable {x : ℝ}
lemma gapE (v : ∀ e : ℕ, e ≤ 1 → Tendsto (y e) atTop (𝓝 x)) :
    Gap E (exp (-x^2)) (-2*x*exp (-x^2)) := by
  apply meanGap v (fun e h => eLimit (v e h))
    (fun m z => (1-z^2/(m:ℝ))^m) (fun m z => -2*z*kernel m z)
  · intro e m h
    have q := y_sq e (by omega : 0 < m) 1
    simp only [mul_one,one_mul] at q
    rw [q,E]
  · intro m h z
    have p : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    convert (((((hasDerivAt_id' z).pow 2).div_const (m:ℝ)).const_sub 1).pow m) using 1
    simp [kernel]
    field_simp
    ring
  · exact fun _ h => (h.const_mul (-2)).mul (kernelLim h)
lemma gapV (v : ∀ e : ℕ, e ≤ 1 → Tendsto (y e) atTop (𝓝 x)) :
    Gap (fun e m => maj (prob e m) m) (probLimit x) (u*exp (-x^2)) := by
  apply meanGap v (fun e h => vLimit (v e h))
    (fun m z => 1/2+U m*(∫ t in (0:ℝ)..z, kernel m t)) (fun m z => U m*kernel m z)
  · intro e m h
    have a := intervalIntegral.mul_integral_comp_mul_left (a:=0) (b:=1) (c:=y e m) (f:=kernel m)
    rw [mul_zero,mul_one] at a
    rw [scaledV e (by omega),←a,mul_assoc]
    rfl
  · intro m _ z
    have c : Continuous (kernel m) := by unfold kernel;fun_prop
    have a := intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable 0 z)
      c.aestronglyMeasurable.stronglyMeasurableAtFilter c.continuousAt
    exact (a.const_mul (U m)).const_add _
  · exact fun _ h => U_lim.mul (kernelLim h)
def J (e m : ℕ) := y e m * mix (prob e m) (maj (prob e m) m) +
    U m * E e m * regular (prob e m) (m:ℝ)⁻¹
lemma gapJ (v : ∀ e : ℕ, e ≤ 1 → Tendsto (y e) atTop (𝓝 x)) :
    Gap J (equation x) (5-probLimit x) := by
  have a := gapV v
  have b := (gapA.mul a).add (gapB.mul ((Gap.num 1).sub a))
  have c := ((Gap.arg v).mul b).add (((Gap.fixed U_lim).mul (gapE v)).mul gapR)
  convert c using 1
  · unfold equation;ring
  · ring
#print axioms gapJ
end Signed
