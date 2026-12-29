import Extension.Cauchy
open Complex Metric Set Filter Topology
noncomputable section
namespace Signed
def outer (Y : ℂ → ℂ → ℂ) (i : ℕ) (g : ℂ) := cc (1/5) (fun z => Y z g) i
def coeffs (Y : ℂ → ℂ → ℂ) (n : IJ) := (cc (7/200) (outer Y n.1) n.2).re
structure Slices (Y : ℂ → ℂ → ℂ) : Prop where
  first : ∀ g : ℂ, ‖g‖ ≤ 7/200 → DifferentiableOn ℂ (fun z => Y z g) (closedBall 0 (1/5))
  second : ∀ i, DifferentiableOn ℂ (outer Y i) (closedBall 0 (7/200))
lemma cauchyBound {Y : ℂ → ℂ → ℂ}
    (b : ∀ z g : ℂ, ‖z‖ ≤ 1/5 → ‖g‖ ≤ 7/200 → ‖Y z g‖ ≤ 0.26) :
    Small (coeffs Y) := by
  intro n
  have k : ∀ g : ℂ, ‖g‖ = 7/200 → ‖outer Y n.1 g‖ ≤ 0.26*5^n.1 := by
    intro g hg
    have z := ccBound (R:=1/5) (f:=fun z => Y z g) (by norm_num)
      (fun z h => b z g h.le hg.le) n.1
    rw [show (1/5:ℝ)⁻¹=5 by norm_num] at z
    exact z
  have t := ccBound (by norm_num : (0:ℝ)<7/200) k n.2
  rw [show (7/200:ℝ)⁻¹=200/7 by norm_num] at t
  exact (abs_re_le_norm _).trans t
lemma jointSum {Y : ℂ → ℂ → ℂ} (h : Slices Y) (b : Small (coeffs Y))
    {x v : ℝ} (hx : 0 ≤ x) (lx : x < 1/5) (hv : 0 ≤ v) (lv : v < 7/200) :
    HasSum (fun n => coeffs Y n * term x v n) (x*(Y x v).re) := by
  have s : Summable (fun n => coeffs Y n * term x v n) := by
    apply Summable.of_norm
    have e (n : IJ) : |term x v n| = term x v n := abs_of_nonneg (by unfold term;positivity)
    simpa only [Real.norm_eq_abs,abs_mul,e] using absolute hx lx hv lv b
  have a := (ccSum (by norm_num : (0:ℝ)<1/5)
    (h.first v (by rw [norm_real,Real.norm_eq_abs,abs_of_nonneg hv];exact lv.le)) hx lx).mul_left x
  have q := s.hasSum.prod_fiberwise (g:=fun i => x*((outer Y i v).re*x^i)) (by
    intro i
    have t := (ccSum (by norm_num : (0:ℝ)<7/200) (h.second i) hv lv).mul_right (x^(i+1))
    dsimp only
    rw [show x*((outer Y i v).re*x^i)=(outer Y i v).re*x^(i+1) by rw [pow_succ];ring]
    apply t.congr_fun
    intro j
    unfold coeffs term
    ring)
  exact q.unique a ▸ s.hasSum
#print axioms cauchyBound
#print axioms jointSum
end Signed
