import Extension.BoxTransfer
import Mathlib.Analysis.Calculus.SmoothSeries
open Real Set Filter Topology
noncomputable section
namespace Signed
structure Values (c : IJ → ℝ) (a : ℕ → ℝ) : Prop where
  bound : ∀ i, |a i| ≤ 10^46/2^i
  val : ∀ w ∈ Ioo (0:ℝ) (3/2), HasSum (fun i : ℕ => a i*w^i) (H c w)
lemma Values.taylor {c : IJ → ℝ} {a : ℕ → ℝ} (v : Values c a) : TaylorData c a := by
  let T := Ioo (0:ℝ) (3/2)
  let g := fun (n : ℕ) (z : ℝ) => a n*z^n
  let d := fun (n : ℕ) (z : ℝ) => a n*n*z^(n-1)
  let b := fun n : ℕ => 10^46*((n:ℝ)*(3/4)^n)
  have s : Summable b := by
    have h := summable_pow_mul_geometric_of_norm_lt_one 1 (r:=(3/4:ℝ)) (by norm_num)
    simpa only [pow_one] using h.mul_left (10^46:ℝ)
  have derivs (n : ℕ) (z : ℝ) (_ : z ∈ T) : HasDerivAt (g n) (d n z) z := by
    simpa only [g,d,←mul_assoc] using (hasDerivAt_pow n z).const_mul (a n)
  have bound (n : ℕ) (z : ℝ) (h : z ∈ T) : ‖d n z‖ ≤ b n := by
    have p := h.1
    rw [norm_eq_abs]
    unfold d b
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),abs_pow,abs_of_pos p]
    have t : z^(n-1) ≤ (3/2:ℝ)^n :=
      (pow_le_pow_left₀ p.le h.2.le _).trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
    apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right (v.bound n) (by positivity)) t
      (by positivity) (by positivity))
    rw [show (3/4:ℝ)^n=(3/2)^n/2^n by rw [←div_pow];norm_num]
    exact le_of_eq (by ring)
  have ev (w : ℝ) (hw : w ∈ T) : HasDerivAt (H c) (∑' n, d n w) w := by
    have f := hasDerivAt_tsum_of_isPreconnected s isOpen_Ioo isPreconnected_Ioo derivs
      bound hw (v.val w hw).summable hw
    apply f.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hw] with y hy
    exact (v.val y hy).tsum_eq.symm
  have inc : Ioc (0:ℝ) (6/5) ⊆ T := fun _ h => ⟨h.1,h.2.trans_lt (by norm_num)⟩
  refine ⟨v.bound,fun w h => v.val w (inc h),?_,fun w h => (ev w (inc h)).continuousAt⟩
  intro w h
  rw [(ev w (inc h)).deriv]
  exact (Summable.of_norm_bounded b s (fun n => bound n w (inc h))).hasSum
#print axioms Values.taylor
end Signed
