import Extension.ErrorBound
import Extension.Tail
open Real MeasureTheory Filter Topology
noncomputable section
namespace Signed
def third (c : IJ → ℝ) := c (2,0) + c (0,1)/8
def bound (c : IJ → ℝ) := 10000 * major c + |c (0,1)|
lemma tsq {m : ℝ} (hm : 0 < m) : t m ^ 2 = m⁻¹ := by
  rw [t,rpow_neg hm.le,←sqrt_eq_rpow,inv_pow,sq_sqrt hm.le]
lemma estimate {ε M m : ℕ} {c : IJ → ℝ} (hc : Small c) (e : Expansion ε M c)
    (hm : max 100 M ≤ m) :
    |2*Failure.deficit ε m - (c (0,0)*t m + c (1,0)*t m^2 + third c*t m^3)| ≤
      bound c * t m ^ 4 := by
  have z : (100:ℝ) ≤ m := by exact_mod_cast (by omega : 100 ≤ m)
  have mp : 0 < (m:ℝ) := by linarith
  have tp := (range (by linarith : (25:ℝ)<m)).1
  have s := tsq mp
  have g := (corrLap mp).2
  have r : (m:ℝ)⁻¹ ≤ 1/100 := by rw [←one_div];exact one_div_le_one_div_of_le (by norm_num) z
  have tu : t m ≤ 1/10 := by nlinarith
  have u : corr m ≤ t m^2 := by
    rw [s,←one_div]
    exact g.2.trans (one_div_le_one_div_of_le mp (by linarith))
  have l := tail3 tp.le tu g.1 u hc (e m (by omega))
  have b := corr_error mp
  rw [←s] at b
  have y := mul_le_mul_of_nonneg_left b (mul_nonneg (abs_nonneg (c (0,1))) tp.le)
  rw [show |c (0,1)| * t m = |c (0,1)*t m| by rw [abs_mul,abs_of_pos tp],←abs_mul,abs_mul (c (0,1)) (t m),abs_of_pos tp] at y
  have w : |c (0,1)| * t m * ((t m ^ 2)^2/16) ≤ |c (0,1)| * t m ^ 4 := by
    have p := mul_le_mul_of_nonneg_left (by linarith : t m ≤ 16)
      (show 0 ≤ |c (0,1)| * t m^4 by positivity)
    linarith
  have v := y.trans w
  rw [abs_le] at l v ⊢
  unfold third bound
  constructor <;> linarith
#print axioms estimate
end Signed
