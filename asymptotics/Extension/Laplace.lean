import Extension.Series
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.Gamma
open MeasureTheory Real Set
noncomputable section
namespace Signed
def tilt (m : ℝ) (f : ℝ → ℝ) (s : ℝ) := exp (-m*s) * f s
def conv (f g : ℝ → ℝ) := convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume
structure Lap (m : ℝ) (f : ℝ → ℝ) (a : ℝ) : Prop where
  pos : ∀ s, 0 ≤ f s
  zero : ∀ s ≤ 0, f s = 0
  int : Integrable (tilt m f)
  val : (∫ s, tilt m f s) = a
lemma tilt_conv (m : ℝ) (f g : ℝ → ℝ) :
    tilt m (conv f g) = conv (tilt m f) (tilt m g) := by
  funext s
  change exp (-m*s) * (∫ u, f u * g (s-u)) = ∫ u, tilt m f u * tilt m g (s-u)
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  unfold tilt
  rw [show -m*s = -m*u + -m*(s-u) by ring,exp_add]
  ring
lemma Lap.mul {m a b : ℝ} {f g : ℝ → ℝ} (hf : Lap m f a) (hg : Lap m g b) :
    Lap m (conv f g) (a*b) := by
  constructor
  · intro s
    exact integral_nonneg (fun u => mul_nonneg (hf.pos u) (hg.pos (s-u)))
  · intro s hs
    change (∫ u, f u*g (s-u)) = 0
    have h (u : ℝ) : f u * g (s-u) = 0 := by
      rcases le_total u 0 with a|a
      · rw [hf.zero u a,zero_mul]
      · rw [hg.zero _ (by linarith),mul_zero]
    simp [h]
  · rw [tilt_conv]
    exact hf.int.integrable_convolution _ hg.int
  · rw [tilt_conv,conv,integral_convolution _ hf.int hg.int,hf.val,hg.val]
    rfl

def power (a : ℝ) : ℝ → ℝ := (Ioi 0).indicator (fun s => s ^ (a-1) / Gamma a)
lemma powerLap {m a : ℝ} (hm : 0 < m) (ha : 0 < a) : Lap m (power a) (m ^ (-a)) := by
  have g := Gamma_pos_of_pos ha
  have e : (∫ s, tilt m (power a) s) = m ^ (-a) := by
    have h : tilt m (power a) = (Ioi 0).indicator (fun s : ℝ => (s ^ (a-1) * exp (-m*s))/Gamma a) := by
      funext s
      by_cases p : 0 < s
      · simp only [tilt,power,indicator_of_mem (mem_Ioi.mpr p)]
        ring
      · simp [tilt,power,p]
    rw [h, integral_indicator measurableSet_Ioi, integral_div]
    have z := integral_rpow_mul_exp_neg_mul_rpow (by norm_num : (0:ℝ)<1)
      (by linarith : -1 < a-1) hm
    simp only [Real.rpow_one,sub_add_cancel,div_one,mul_one] at z
    rw [z,mul_div_cancel_right₀ _ g.ne']
  refine ⟨?_,?_,?_,e⟩
  · intro s
    by_cases p : 0 < s
    · simp only [power,indicator_of_mem (mem_Ioi.mpr p)]
      positivity
    · simp [power,p]
  · intro s hs; simp [power,not_lt.mpr hs]
  · by_contra n
    rw [integral_undef n] at e
    exact (Real.rpow_pos_of_pos hm (-a)).ne e
#print axioms powerLap
#print axioms Lap.mul
end Signed
