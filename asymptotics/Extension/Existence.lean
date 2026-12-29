import Extension.Disk
import Mathlib.Analysis.Complex.AbsMax
open Complex Metric Set Filter Topology
noncomputable section
namespace Signed
variable {R : ℝ} {f : ℂ → ℂ}
lemma toBoundary (p : 0 < R) (d : DifferentiableOn ℂ f (closedBall 0 R))
    {x : ℂ} (h : x ∈ closedBall (0:ℂ) R) :
    ∃ z : ℂ, ‖z‖ = R ∧ ‖f x‖ ≤ ‖f z‖ := by
  have hd : DiffContOnCl ℂ f (closedBall 0 R) :=
    ⟨d,by rw [isClosed_closedBall.closure_eq]; exact d.continuousOn⟩
  obtain ⟨z,hz,e⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_closedBall ⟨x,h⟩ hd
  rw [frontier_closedBall _ p.ne',mem_sphere,dist_zero_right] at hz
  exact ⟨z,hz,e (subset_closure h)⟩
lemma fixedExists (p : 0 < R) (d : DifferentiableOn ℂ f (closedBall 0 R))
    (k : ∀ z : ℂ, ‖z‖ = R → ‖f z‖ ≤ 0.96*R) :
    ∃ a ∈ closedBall (0:ℂ) R, f a = a := by
  by_contra! h
  let g := fun z => (f z - (0.95:ℂ)*z)/(f z-z)
  have dg : DifferentiableOn ℂ g (closedBall 0 R) :=
    (d.sub ((differentiableOn_const (0.95:ℂ)).mul differentiableOn_id)).div (d.sub differentiableOn_id)
      (fun z hz => sub_ne_zero.mpr (h z hz))
  have z0 := mem_closedBall_self (x:=(0:ℂ)) p.le
  obtain ⟨z,e,l⟩ := toBoundary p dg z0
  have g0 : g 0 = 1 := by simp [g,div_self (h 0 z0)]
  rw [g0,norm_one] at l
  have q := contractionCircle (show 0 < ‖z‖ by rwa [e]) (show ‖f z‖ ≤ 0.96*‖z‖ by rw [e];exact k z e)
  unfold g at l
  rw [norm_div] at l
  exact not_le_of_gt ((div_lt_one (lt_of_le_of_lt (norm_nonneg _) q)).mpr q) l
#print axioms fixedExists
end Signed
