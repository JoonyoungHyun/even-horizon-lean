import Extension.Secant
open MeasureTheory Real Set Filter Topology Failure
noncomputable section
namespace Signed
variable {d : ℕ} {f : ℝ → ℝ} {z u : ℝ}
lemma shoulder (hd : 0 < d) (h : Crossing f z u) :
    ∃ p ∈ Ioo z u, LocalSign volume X (aux d z f) d (slope d p) := by
  have g := strict_peak hd h.pos (h.pos.trans h.after) h.after.ne'
  have cz : ContinuousAt (score d (slope d z)) z := by
    have c := xc h.pos
    unfold score phase
    exact (c.log (xp z).ne').add (continuousAt_const.mul
      ((continuousAt_const.sub (c.pow d)).log (sub_pos.mpr (xpow hd z)).ne'))
  obtain ⟨i,j,hij,bj⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (lt_mem_nhds h.pos) (cz.preimage_mem_nhds (lt_mem_nhds g)))
  obtain ⟨t,it,tz⟩ := exists_between hij.1
  have et := bj (show t ∈ Ioo i j from ⟨it,tz.trans hij.2⟩)
  have ht : 0 < t := et.1
  have ct (s : ℝ) : ContinuousAt (fun p => score d (slope d p) s) z := by
    unfold score phase
    exact continuousAt_const.add ((slopeC d).continuousAt.mul continuousAt_const)
  have e : ∀ᶠ p in 𝓝 z, score d (slope d p) u < score d (slope d p) t :=
    (ct u).eventually_lt (ct t) et.2
  obtain ⟨l,v,hlv,q⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem (gt_mem_nhds h.after) e)
  obtain ⟨p,zp,pv⟩ := exists_between hlv.2
  have ep := q (show p ∈ Ioo l v from ⟨hlv.1.trans zp,pv⟩)
  have pu : p < u := ep.1
  refine ⟨p,⟨zp,pu⟩,?_⟩
  let r := slope d p
  let b := score d r u
  have gap : b < score d r t := ep.2
  have pos : 0 < aux d z f t := mul_pos (sub_pos.mpr (wm hd ht tz))
    ((h.first t ⟨ht,tz⟩).trans_le (le_max_right _ _))
  have cf : ContinuousAt (aux d z f) t :=
    (continuousAt_const.sub (continuousAt_const.sub ((xc ht).pow d))).mul
      (continuousAt_const.max (h.cont t ⟨ht,tz.trans h.after⟩))
  obtain ⟨a,ba,ap⟩ := exists_between gap
  obtain ⟨v,vp,vf⟩ := exists_between pos
  have cs : ContinuousAt (score d r) t := by
    have c := xc ht
    unfold score phase
    exact (c.log (xp t).ne').add (continuousAt_const.mul
      ((continuousAt_const.sub (c.pow d)).log (sub_pos.mpr (xpow hd t)).ne'))
  obtain ⟨i,j,ij,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem
    (cf.preimage_mem_nhds (lt_mem_nhds vf)) (cs.preimage_mem_nhds (lt_mem_nhds ap)))
  have lt := ij.1.trans ij.2
  refine ⟨(Ioo i j).indicator (fun _ => v),a,b,ba,?_,?_,?_,?_⟩
  · rw [integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const.mpr (Or.inr (by simp [Real.volume_Ioo]))
  · rw [integral_indicator measurableSet_Ioo,setIntegral_const,Real.volume_real_Ioo_of_le lt.le,smul_eq_mul]
    exact mul_pos (sub_pos.mpr lt) vp
  · intro x z
    by_cases hx : x ∈ Ioo i j
    · rw [indicator_of_mem hx]
      exact ⟨le_of_lt (sub hx).1,le_of_lt (sub hx).2⟩
    · rw [indicator_of_not_mem hx] at z
      exact False.elim ((lt_irrefl 0) z)
  · intro x neg
    have ux : u ≤ x := by
      by_contra! xu
      by_cases px : 0 < x
      · rcases lt_trichotomy x z with xl|xl|xl
        · exact not_lt_of_ge (mul_nonneg (sub_nonneg.mpr (wm hd px xl).le)
            (le_max_left 0 (f x))) neg
        · simp [aux,xl] at neg
        · simp [aux,max_eq_left (h.neg x ⟨xl,xu⟩).le] at neg
      · simp [aux,h.zero x (le_of_not_gt px)] at neg
    have hu' := h.pos.trans h.after
    refine ⟨X u,xp u,xpow hd u,?_,le_rfl⟩
    apply mul_nonpos_of_nonpos_of_nonneg
    · rcases ux.eq_or_lt with rfl|hx
      · exact sub_nonpos.mpr le_rfl
      · exact sub_nonpos.mpr (antix hd hu' hx).le
    · have e' := mul_le_mul_of_nonneg_right (slope_mono hd pu).le
        (show 0 ≤ (d:ℝ)*X u^d from mul_nonneg (by positivity) (pow_pos (xp u) _).le)
      linarith [critical hd hu']
#print axioms shoulder
end Signed
