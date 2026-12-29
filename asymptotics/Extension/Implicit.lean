import Extension.Triangle
open Filter Topology
noncomputable section
namespace Signed
theorem implicitRoot {F : P3 → ℂ} {Y : P2 → ℂ} {p : P2}
    (h : AnalyticAt ℂ F (p,Y p)) (d : ‖deriv (fun w => F (p,w)) (Y p)‖ < 1)
    (q : F (p,Y p) = Y p) (l : ‖Y p‖ < 0.26)
    (u : ∀ᶠ r in 𝓝 p, ∀ x : ℂ, ‖x‖ < 0.26 → F (r,x) = x → x = Y r) :
    AnalyticAt ℂ Y p := by
  let a := (p,Y p)
  obtain ⟨i,e⟩ := triInvertible h d
  have g : AnalyticAt ℂ (tri F) a := by
    unfold tri
    exact ((ContinuousLinearMap.fst ℂ P2 ℂ).analyticAt _ : AnalyticAt ℂ (fun z : P3 => z.1) a).prod
      (((ContinuousLinearMap.snd ℂ P2 ℂ).analyticAt _ : AnalyticAt ℂ (fun z : P3 => z.2) a).sub h)
  have b := g.hasStrictFDerivAt
  rw [e] at b
  let T := b.toPartialHomeomorph (tri F)
  have ha : a ∈ T.source := b.mem_toPartialHomeomorph_source
  have c := T.analyticAt_symm' ha g e
  have w : T a = (p,0) := by change (p,Y p-F (p,Y p)) = _;rw [q,sub_self]
  rw [w] at c
  let j := fun z : P2 => (z,(0:ℂ))
  have s : AnalyticAt ℂ (T.symm ∘ j) p := c.comp (f:=j) (by unfold j;fun_prop)
  have t : AnalyticAt ℂ (fun z => (T.symm (j z)).2) p :=
    ((ContinuousLinearMap.snd ℂ P2 ℂ).analyticAt _ : AnalyticAt ℂ (fun z : P3 => z.2) ((T.symm ∘ j) p)).comp s
  have eq : T.symm (j p) = a := by unfold j;rw [←w,T.left_inv ha]
  have lt : ‖(T.symm (j p)).2‖ < 0.26 := by rw [eq];exact l
  have mem : j p ∈ T.target := by unfold j;rw [←w];exact T.map_source ha
  have jc : ContinuousAt j p := by unfold j;fun_prop
  apply t.congr
  filter_upwards [u,t.continuousAt.norm.eventually (gt_mem_nhds lt),
    jc.eventually (T.open_target.mem_nhds mem)] with r hr lr mr
  apply hr _ lr
  have z := T.right_inv mr
  change ((T.symm (j r)).1,(T.symm (j r)).2-F (T.symm (j r))) = (r,(0:ℂ)) at z
  have j1 : (T.symm (j r)).1 = r := congrArg Prod.fst z
  have j2 : (T.symm (j r)).2-F (T.symm (j r)) = 0 := congrArg Prod.snd z
  have z' : (r,(T.symm (j r)).2) = T.symm (j r) := Prod.ext j1.symm rfl
  rw [z']
  exact (sub_eq_zero.mp j2).symm
#print axioms implicitRoot
end Signed
