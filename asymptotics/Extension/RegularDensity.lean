import Extension.Branch
import Extension.Differentiate
open Metric Set
noncomputable section
namespace Signed
structure ExtensionH (c : IJ → ℝ) (G : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ G (closedBall 0 2)
  bound : ∀ z : ℂ, ‖z‖ = 2 → ‖G z‖ ≤ 10^46
  ray : ∀ w ∈ Ioo (0:ℝ) (3/2), (G w).re = H c w
def realCoeff (G : ℂ → ℂ) (n : ℕ) := (cc 2 G n).re
theorem regularTaylor {c : IJ → ℝ} {G : ℂ → ℂ} (h : ExtensionH c G) :
    TaylorData c (realCoeff G) := by
  apply Values.taylor
  constructor
  · intro i
    have z := ccBound (by norm_num) h.bound i
    rw [inv_pow,←div_eq_mul_inv] at z
    exact (Complex.abs_re_le_norm _).trans z
  · intro w hw
    rw [←h.ray w hw]
    exact ccSum (by norm_num) h.diff hw.1.le (by linarith [hw.2])
#print axioms regularTaylor
end Signed
