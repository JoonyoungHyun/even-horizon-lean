import Extension.Certificate
open MeasureTheory Real Set Filter Topology Failure
noncomputable section
namespace Signed
def W (d : ℕ) (s : ℝ) := 1 - X s^d
def aux (d : ℕ) (z : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
    (W d z-W d x) * max 0 (f x)
variable {d : ℕ} {f : ℝ → ℝ} {z u : ℝ}
lemma wp (hd : 0 < d) (s : ℝ) : 0 < W d s := sub_pos.mpr (xpow hd s)
lemma wm (hd : 0 < d) {x y : ℝ} (hx : 0 < x) (hy : x < y) :
    W d x < W d y := sub_lt_sub_left (antix hd hx hy) _
lemma wu (d : ℕ) (s : ℝ) : W d s ≤ 1 := sub_le_self _ (pow_pos (xp s) d).le
lemma secant {x y k w c : ℝ} (h : x < y) (hk : y ≤ k) (hw : 0 < w) (hc : 0 < c) :
    ((y-x)/c) * (c-w) * exp (k*log (w/c)) ≤ exp (x*log (w/c)) - exp (y*log (w/c)) := by
  let r := log (w/c)
  have e : (y-x)/c*(c-w) ≤ (x-y)*r := by
    have t := mul_le_mul_of_nonpos_left (log_le_sub_one_of_pos (div_pos hw hc))
      (sub_nonpos.mpr h.le)
    apply le_trans _ t
    exact le_of_eq (by field_simp;ring)
  have b := mul_le_mul_of_nonneg_right (add_one_le_exp ((x-y)*r)) (exp_pos (y*r)).le
  rw [←exp_add,show (x-y)*r+y*r=x*r by ring] at b
  apply le_trans (mul_le_mul_of_nonneg_right e (exp_pos (k*r)).le)
  apply le_trans _ (by linarith only [b] : (x-y)*r*exp (y*r) ≤ exp (x*r)-exp (y*r))
  rcases le_total 0 r with a|a
  · exact mul_le_mul_of_nonpos_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk a))
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) a)
  · exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_right hk a))
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.le) a)

lemma auxInt {m : ℕ} (hd : 0 < d) (z : ℝ) (h : Integrable (fun s => X s^m*f s)) :
    Integrable (fun s => X s^m*aux d z f s) := by
  have a := (integrable_zero ℝ ℝ volume).sup h
  have b : Measurable (fun s => W d z-W d s) := by
    unfold W;have := xm;fun_prop
  have t := a.bdd_mul b.aestronglyMeasurable (by
    refine ⟨1,fun s => ?_⟩
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [wp hd s,wp hd z,wu d s,wu d z])
  apply t.congr
  filter_upwards with s
  unfold aux
  rw [mul_left_comm (X s^m),mul_max_of_nonneg _ _ (pow_pos (xp s) m).le,mul_zero]
  rfl
#print axioms secant
#print axioms auxInt
end Signed
