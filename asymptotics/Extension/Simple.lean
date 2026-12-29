import Extension.Existence
import Mathlib.Analysis.Complex.RemovableSingularity
open Complex Metric Set Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace Signed
variable {R : ℝ} {f : ℂ → ℂ}
theorem simpleFixed (p : 0 < R) (d : DifferentiableOn ℂ f (closedBall 0 R))
    (k : ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ 0.96*R) :
    ∃ a : ℂ, ‖a‖ < R ∧ f a = a ∧ ‖deriv f a‖ < 1 ∧
      ∀ b : ℂ, ‖b‖ ≤ R → f b = b → b = a := by
  have inside (x : ℂ) (hx : x ∈ closedBall (0:ℂ) R) : ‖f x‖ < R := by
    obtain ⟨z,e,h⟩ := toBoundary p d hx
    linarith [k z e]
  obtain ⟨a,ha,e⟩ := fixedExists p d k
  have l := inside a ha
  rw [e] at l
  let B := fun z => (R:ℂ)^2-conj a*z
  have bpos (x : ℂ) (hx : ‖x‖ < R) : R*‖x-a‖ < ‖B x‖ := by
    obtain ⟨h,t⟩ := diskLess l hx.le
    exact lt_of_le_of_ne h (fun j => hx.ne (t.mp j))
  have nz (x : ℂ) (hx : x ∈ closedBall (0:ℂ) R) : B (f x) ≠ 0 :=
    norm_pos_iff.mp ((mul_nonneg p.le (norm_nonneg _)).trans_lt (bpos _ (inside x hx)))
  let g := fun z => dslope f a z * B z / B (f z)
  have mem : closedBall (0:ℂ) R ∈ 𝓝 a := closedBall_mem_nhds_of_mem (by rwa [mem_ball,dist_zero_right])
  have ds := (Complex.differentiableOn_dslope mem).mpr d
  have dg : DifferentiableOn ℂ g (closedBall 0 R) := by
    unfold g B
    exact (ds.mul ((differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id))).div
      ((differentiableOn_const _).sub ((differentiableOn_const _).mul d)) nz
  have small (x : ℂ) (hx : x ∈ closedBall (0:ℂ) R) : ‖g x‖ < 1 := by
    obtain ⟨z,t,h⟩ := toBoundary p dg hx
    apply h.trans_lt
    have hz : z ∈ closedBall (0:ℂ) R := by rw [mem_closedBall,dist_zero_right,t]
    have r := bpos _ (inside z hz)
    have q := sub_smul_dslope f a z
    rw [smul_eq_mul,e] at q
    unfold g
    rw [norm_div,norm_mul,div_lt_one (norm_pos_iff.mpr (nz z hz)),
      show ‖B z‖ = R*‖z-a‖ from ((diskLess l t.le).2.mpr t).symm]
    rw [←q,norm_mul] at r
    linarith
  have eq (b : ℂ) (hb : b ∈ closedBall (0:ℂ) R) (eb : f b = b) : g b = dslope f a b := by
    have t := nz b hb
    rw [eb] at t
    unfold g
    rw [eb,mul_div_cancel_right₀ _ t]
  have q := small a ha
  rw [eq a ha e,dslope_same] at q
  refine ⟨a,l,e,q,?_⟩
  intro b hb eb
  by_contra ne
  have h : b ∈ closedBall (0:ℂ) R := by rwa [mem_closedBall,dist_zero_right]
  have r := small b h
  have t := sub_smul_dslope f a b
  rw [smul_eq_mul,e,eb] at t
  have one := mul_left_cancel₀ (sub_ne_zero.mpr ne) (t.trans (mul_one _).symm)
  rw [eq b h eb,one,norm_one] at r
  exact lt_irrefl _ r
#print axioms simpleFixed
end Signed
