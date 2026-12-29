import Extension.Phase
open MeasureTheory Real Set Filter Topology Failure
noncomputable section
namespace Signed
variable {d : ℕ} {p l u : ℝ}
lemma localSignOf (hd : 0 < d) (hl : 0 < l) (hp : l < p) (hu : p < u)
    {F : ℝ → ℝ} (cf : ContinuousAt F p) (pos : 0 < F p)
    (nonneg : ∀ x ≤ 0, F x = 0) (inside : ∀ x ∈ Ioo l u, 0 ≤ F x) :
    LocalSign volume X F d (slope d p) := by
  have h := hl.trans hp
  have hu' := h.trans hu
  let r := slope d p
  let b := max (score d r l) (score d r u)
  have g : b < score d r p := max_lt (strict_peak hd h hl hp.ne) (strict_peak hd h hu' hu.ne')
  obtain ⟨a,ba,ap⟩ := exists_between g
  obtain ⟨v,vp,vf⟩ := exists_between pos
  have cs : ContinuousAt (score d r) p := by
    have c := xc h
    unfold score phase
    exact (c.log (xp p).ne').add (continuousAt_const.mul
      ((continuousAt_const.sub (c.pow d)).log (sub_pos.mpr (xpow hd p)).ne'))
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
    have px : 0 < x := lt_of_not_ge (fun z => not_lt_of_ge (nonneg x z).symm.le neg)
    by_cases xl : x ≤ l
    · refine ⟨X l,xp l,xpow hd l,?_,le_max_left _ _⟩
      apply mul_nonpos_of_nonneg_of_nonpos
      · rcases xl.eq_or_lt with rfl|t
        · exact sub_nonneg.mpr le_rfl
        · exact sub_nonneg.mpr (antix hd px t).le
      · have e := mul_le_mul_of_nonneg_right (slope_mono hd hp).le
          (show 0 ≤ (d:ℝ)*X l^d from mul_nonneg (by positivity) (pow_pos (xp l) _).le)
        linarith [critical hd hl]
    · have xu' : u ≤ x := le_of_not_gt (fun z => not_lt_of_ge (inside x ⟨lt_of_not_ge xl,z⟩) neg)
      refine ⟨X u,xp u,xpow hd u,?_,le_max_right _ _⟩
      apply mul_nonpos_of_nonpos_of_nonneg
      · rcases xu'.eq_or_lt with rfl|t
        · exact sub_nonpos.mpr le_rfl
        · exact sub_nonpos.mpr (antix hd hu' t).le
      · have e := mul_le_mul_of_nonneg_right (slope_mono hd hu).le
          (show 0 ≤ (d:ℝ)*X u^d from mul_nonneg (by positivity) (pow_pos (xp u) _).le)
        linarith [critical hd hu']
#print axioms localSignOf
end Signed
