import Extension.Rates
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open MeasureTheory Real Set Filter Topology
noncomputable section
namespace Signed
/-- Regularized density, only evaluated at positive arguments. -/
def H (c : IJ → ℝ) (w : ℝ) := w * rho c (w^2)
structure Certificate (c : IJ → ℝ) (a b l r : ℝ) : Prop where
  ap : 0 < a
  al : a < l
  lr : l < r
  rb : r < b
  cont : ∀ x ∈ Ioo 0 b, ContinuousAt (H c) x
  pos : ∀ x ∈ Ioc 0 a, 0 < H c x
  dec : ∀ x ∈ Ioo a b, deriv (H c) x < 0
  left : 0 < H c l
  right : H c r < 0

theorem certified {c : IJ → ℝ} {a b l r : ℝ} (q : Certificate c a b l r) :
    ∃ w ∈ Ioo l r, H c w = 0 ∧ deriv (H c) w < 0 ∧
      Crossing (fun s => rho c s / 2) (w^2) (b^2) := by
  have h : ContinuousOn (H c) (Ioo 0 b) := fun x hx => (q.cont x hx).continuousWithinAt
  have sub : Icc l r ⊆ Ioo 0 b := fun _ hx =>
    ⟨(q.ap.trans q.al).trans_le hx.1,hx.2.trans_lt q.rb⟩
  obtain ⟨w,hw,ew⟩ := intermediate_value_Icc' q.lr.le (h.mono sub)
    (show (0:ℝ) ∈ Icc (H c r) (H c l) from ⟨q.right.le,q.left.le⟩)
  have lw := lt_of_le_of_ne hw.1 (fun e => q.left.ne (by rw [e,ew]))
  have wr := lt_of_le_of_ne hw.2 (fun e => q.right.ne (e ▸ ew))
  have wp := (sub hw).1
  have wb := (sub hw).2
  have wa : w ∈ Ioo a b := ⟨q.al.trans lw,wb⟩
  have anti := strictAntiOn_of_deriv_neg (convex_Ioo a b)
    (h.mono (Ioo_subset_Ioo q.ap.le le_rfl)) (fun x hx => q.dec x (interior_subset hx))
  have e (s : ℝ) (hs : 0 < s) : rho c s / 2 = H c (√s) / (2*√s) := by
    unfold H
    rw [sq_sqrt hs.le]
    field_simp
    ring
  have bp := wp.trans wb
  refine ⟨w,⟨lw,wr⟩,ew,q.dec w wa,⟨by positivity,by nlinarith,?_,?_,?_,?_,?_⟩⟩
  · intro x hx;rw [support c hx,zero_div]
  · intro x hx
    have p := hx.1
    have i : √x ∈ Ioo 0 b := ⟨by positivity,by nlinarith [sq_sqrt p.le,hx.2]⟩
    have sc := Real.continuous_sqrt.continuousAt (x:=x)
    apply (((q.cont _ i).comp sc).div (continuousAt_const.mul sc)
      (by positivity : (2:ℝ)*√x ≠ 0)).congr
    filter_upwards [lt_mem_nhds p] with s hs
    exact (e s hs).symm
  · intro x hx
    have p := hx.1
    have xp := sqrt_pos.mpr p
    have lt : √x < w := by nlinarith [sq_sqrt p.le,hx.2]
    rw [e x p]
    apply div_pos _ (by positivity)
    rcases le_or_gt (√x) a with i|i
    · exact q.pos _ ⟨xp,i⟩
    · exact ew.symm.trans_lt (anti ⟨i,lt.trans wb⟩ wa lt)
  · rw [e _ (by positivity),sqrt_sq wp.le,ew,zero_div]
  · intro x hx
    have p : 0 < x := (sq_nonneg w).trans_lt hx.1
    have xp := sqrt_pos.mpr p
    have lt : w < √x := by nlinarith [sq_sqrt p.le,hx.1]
    have i : √x ∈ Ioo a b := ⟨wa.1.trans lt,by nlinarith [sq_sqrt p.le,hx.2]⟩
    rw [e x p]
    exact div_neg_of_neg_of_pos ((anti wa i lt).trans_eq ew) (by positivity)
#print axioms certified

theorem slopeFromCertificate {c : IJ → ℝ} {a b l r : ℝ} {ε d M : ℕ}
    (hd : 0 < d) (hc : Small c) (series : Expansion ε M c) (q : Certificate c a b l r) :
    ∃ w ∈ Ioo l r, H c w = 0 ∧ deriv (H c) w < 0 ∧
      Tendsto (fun m : ℕ => (Failure.K d (Failure.deficit ε) m : ℝ) / m)
        atTop (𝓝 ((exp (d*w^2)-1)/d)) := by
  obtain ⟨w,hw,e,h,s⟩ := certified q
  exact ⟨w,hw,e,h,limit hd hc series s⟩
#print axioms slopeFromCertificate
end Signed
