import Extension.ParityContrast
open Real Filter Topology EvenProof
noncomputable section
namespace Signed
def balance (e m : ℕ) (p : ℝ) :=
  if e = 1 then analyticB p m else
    analyticA p m - (w2 p * analyticB p (m-2) + w3 p * analyticB p (m-3) + w4 p * analyticB p (m-4))
lemma enters {e : ℕ} (he : e ≤ 1) :
    ∀ᶠ m : ℕ in atTop, 0.49 ≤ prob e m ∧ prob e m < 1/2 ∧
      balance e m (prob e m) = 0 ∧ |y e m| < 0.26 ∧ t m * y e m = 2*Failure.deficit e m := by
  obtain ⟨x,hx,h,v⟩ := scaledLimit
  have b : probLimit x ≤ 1 := by
    apply le_of_tendsto (vLimit (v e he))
    filter_upwards [eventually_ge_atTop 50] with m hm
    have i := p_bounds he hm
    exact (majbounds (by linarith [i.1] : 0 ≤ prob e m) i.2.le (by omega : 0 < m)).2
  have j : |x| < 0.26 := by
    rw [abs_of_pos hx.1]
    have t := mul_le_of_le_one_right upos.le (exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg x)))
    unfold equation at h
    nlinarith [mul_le_mul_of_nonneg_left b hx.1.le,ult]
  filter_upwards [eventually_ge_atTop 50,exactEven,(v e he).abs.eventually (gt_mem_nhds j)] with m hm ev l
  obtain ⟨a,c⟩ := p_bounds he hm
  refine ⟨a,c,?_,l,?_⟩
  · interval_cases e
    · exact sub_eq_zero.mpr ev
    · exact exactOdd _ hm
  · have p : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    rw [t,rpow_neg p.le,←sqrt_eq_rpow,y,inv_mul_cancel_left₀ (sqrt_pos.mpr p).ne']
    unfold bias prob Failure.deficit
    ring
#print axioms enters
end Signed
