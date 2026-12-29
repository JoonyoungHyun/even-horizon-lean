import Extension.Branch
open Metric Set Filter Topology
noncomputable section
namespace Signed
def Joint (Y : ℂ → ℂ → ℂ) : Prop :=
  ∀ z g : ℂ, ‖z‖ ≤ 1/5 → ‖g‖ ≤ 7/200 → AnalyticAt ℂ (Function.uncurry Y) (z,g)
lemma partialAnalytic {Y : ℂ → ℂ → ℂ} {x : ℂ × ℂ}
    (h : AnalyticAt ℂ (Function.uncurry Y) x) (n : ℕ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => iteratedDeriv n (fun z => Y z p.2) p.1) x := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ n ih =>
    let f := fun p : ℂ × ℂ => iteratedDeriv n (fun z => Y z p.2) p.1
    let L := ContinuousLinearMap.apply ℂ ℂ ((1,0) : ℂ × ℂ)
    have a : AnalyticAt ℂ (L ∘ fderiv ℂ f) x := (L.analyticAt (fderiv ℂ f x)).comp (f:=fderiv ℂ f) ih.fderiv
    apply a.congr
    filter_upwards [ih.eventually_analyticAt] with y hy
    have b : HasDerivAt (fun z : ℂ => (z,y.2)) (1,0) y.1 :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    have t := (show HasFDerivAt f (fderiv ℂ f y) ((fun z : ℂ => (z,y.2)) y.1) from
      hy.differentiableAt.hasFDerivAt).comp_hasDerivAt y.1 b
    rw [iteratedDeriv_succ]
    exact t.deriv.symm
lemma Joint.slices {Y : ℂ → ℂ → ℂ} (h : Joint Y) : Slices Y := by
  have d (g : ℂ) (hg : ‖g‖ ≤ 7/200) : DifferentiableOn ℂ (fun z => Y z g) (closedBall 0 (1/5)) := by
    intro z hz
    rw [mem_closedBall,dist_zero_right] at hz
    have l : AnalyticAt ℂ (fun z : ℂ => (z,g)) z := by fun_prop
    exact ((h z g hz hg).comp (f:=fun z => (z,g)) l).differentiableAt.differentiableWithinAt
  refine ⟨d,?_⟩
  intro i g hg
  rw [mem_closedBall,dist_zero_right] at hg
  have l : AnalyticAt ℂ (fun g : ℂ => ((0:ℂ),g)) g := by fun_prop
  have a := (partialAnalytic (h 0 g (by norm_num) hg) i).comp l
  have r : DifferentiableAt ℂ (fun t => iteratedDeriv i (fun z => Y z t) 0 / i.factorial) g :=
    a.differentiableAt.div_const _
  apply r.differentiableWithinAt.congr
  all_goals
    first | intro v hv | skip
    let R : NNReal := ⟨1/5,by norm_num⟩
    first | rw [mem_closedBall,dist_zero_right] at hv | skip
    have q := (d _ (by assumption)).hasFPowerSeriesOnBall (R:=R) (by change (0:ℝ)<1/5;norm_num)
    unfold outer cc
    have e := q.hasFPowerSeriesAt.eq_formalMultilinearSeries q.analyticAt.hasFPowerSeriesAt
    exact (congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff i) e).trans
      FormalMultilinearSeries.coeff_ofScalars
#print axioms Joint.slices
end Signed
