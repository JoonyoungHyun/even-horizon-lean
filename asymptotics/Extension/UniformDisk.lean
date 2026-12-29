import Extension.Implicit
open Filter Topology Set Metric
noncomputable section
namespace Signed
def flatten (F : Map3) (v : P3) := F v.1.1 v.1.2 v.2
structure Control (F : Map3) : Prop where
  hol : ∀ z g : ℂ, ‖z‖ ≤ 1/5 → ‖g‖ ≤ 7/200 →
    ∀ x : ℂ, ‖x‖ ≤ 0.26 → AnalyticAt ℂ (flatten F) ((z,g),x)
  edge : ∀ z g : ℂ, ‖z‖ ≤ 1/5 → ‖g‖ ≤ 7/200 →
    ∀ x : ℂ, ‖x‖ = 0.26 → ‖F z g x‖ < 0.96*0.26
lemma nearby {K : Set ℂ} (hk : IsCompact K) {p : P2} {Q : P3 → Prop}
    (h : ∀ x ∈ K, ∀ᶠ y in 𝓝 (p,x), Q y) :
    ∀ᶠ r in 𝓝 p, ∀ x ∈ K, Q (r,x) := by
  have sub : ({p} : Set P2) ×ˢ K ⊆ interior {y | Q y} := by
    rintro ⟨z,x⟩ ⟨hz,hx⟩
    change z = p at hz
    subst z
    exact mem_interior_iff_mem_nhds.mpr (h _ hx)
  obtain ⟨U,V,ho,_,hp,hv,w⟩ := generalized_tube_lemma isCompact_singleton hk isOpen_interior sub
  filter_upwards [ho.mem_nhds (hp (mem_singleton p))] with r hr
  intro x hx
  exact interior_subset (w (show (r,x) ∈ U ×ˢ V from ⟨hr,hv hx⟩))
lemma sliceDiff {F : Map3} {r : P2}
    (h : ∀ x ∈ closedBall (0:ℂ) 0.26, AnalyticAt ℂ (flatten F) (r,x)) :
    DifferentiableOn ℂ (F r.1 r.2) (closedBall 0 0.26) := by
  intro x hx
  have a : AnalyticAt ℂ (fun x : ℂ => (r,x)) x := by fun_prop
  exact ((h x hx).comp (f:=fun x => (r,x)) a).differentiableAt.differentiableWithinAt
lemma Control.disk {F : Map3} (h : Control F) : DiskMap F := by
  refine ⟨fun z g l k => sliceDiff (r:=(z,g)) ?_,fun z g l k x t => (h.edge z g l k x t).le⟩
  intro x hx
  rw [mem_closedBall,dist_zero_right] at hx
  exact h.hol z g l k x hx
set_option maxHeartbeats 1200000 in
lemma Control.joint {F : Map3} (h : Control F) : Joint (rootY F) := by
  intro z g l k
  obtain ⟨a,e,t,_⟩ := rootSpec h.disk l k
  have v := h.hol z g l k
  refine implicitRoot (F:=flatten F) (p:=(z,g)) (Y:=Function.uncurry (rootY F)) (v _ a.le) t e a ?_
  have u := nearby (p:=(z,g)) (Q:=AnalyticAt ℂ (flatten F)) (isCompact_closedBall (0:ℂ) 0.26) (by
    intro x hx
    rw [mem_closedBall,dist_zero_right] at hx
    exact (v x hx).eventually_analyticAt)
  have b := nearby (p:=(z,g)) (Q:=fun y => ‖flatten F y‖ < 0.96*0.26)
    (isCompact_sphere (0:ℂ) 0.26) (by
      intro x hx
      rw [mem_sphere,dist_zero_right] at hx
      exact (v x hx.le).continuousAt.norm.eventually (gt_mem_nhds (h.edge _ _ l k x hx)))
  filter_upwards [u,b] with r hr br
  intro x hx ex
  obtain ⟨w,_,_,_,j⟩ := simpleFixed (by norm_num) (sliceDiff hr) (by
    intro y hy
    exact (br y (by rwa [mem_sphere,dist_zero_right])).le)
  have q : ∃ a : ℂ, ‖a‖ < 0.26 ∧ F r.1 r.2 a = a := ⟨x,hx,ex⟩
  have s := Classical.choose_spec q
  change x = rootY F r.1 r.2
  rw [rootY,dif_pos q]
  exact (j x hx.le ex).trans (j _ s.1.le s.2).symm
#print axioms Control.joint
end Signed
