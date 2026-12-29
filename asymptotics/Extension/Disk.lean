import Extension.Results
open Complex Metric Set Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace Signed
lemma contractionCircle {v z : ℂ} (p : 0 < ‖z‖) (h : ‖v‖ ≤ 0.96*‖z‖) :
    ‖v - (0.95:ℂ)*z‖ < ‖v-z‖ := by
  have t : ‖v - (0.95:ℂ)*z‖^2 = 0.95*‖v-z‖^2 + 0.05*(‖v‖^2-0.95*‖z‖^2) := by
    simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im]
    norm_num
    ring
  nlinarith [sq_nonneg ‖v-z‖,norm_nonneg (v-z),sq_pos_of_pos p,
    pow_le_pow_left₀ (norm_nonneg v) h 2]
lemma diskIdentity (a z : ℂ) (R : ℝ) :
    ‖(R:ℂ)^2-conj a*z‖^2 - R^2*‖z-a‖^2 = (R^2-‖a‖^2)*(R^2-‖z‖^2) := by
  simp only [←Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    pow_two,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.ofReal_re,Complex.ofReal_im]
  ring
lemma diskLess {a z : ℂ} {R : ℝ} (ha : ‖a‖ < R) (hz : ‖z‖ ≤ R) :
    (R*‖z-a‖ ≤ ‖(R:ℂ)^2-conj a*z‖) ∧ (R*‖z-a‖ = ‖(R:ℂ)^2-conj a*z‖ ↔ ‖z‖ = R) := by
  have q := diskIdentity a z R
  have p : 0 < R^2-‖a‖^2 := by nlinarith [norm_nonneg a]
  have l : 0 ≤ R^2-‖z‖^2 := by nlinarith [norm_nonneg z]
  have h := mul_nonneg p.le l
  have k := norm_nonneg ((R:ℂ)^2-conj a*z)
  rw [←mul_pow] at q
  have j := mul_nonneg ((norm_nonneg a).trans ha.le) (norm_nonneg (z-a))
  refine ⟨by nlinarith,?_,?_⟩
  · intro e
    by_contra hn
    have t : 0 < R^2-‖z‖^2 := by nlinarith [lt_of_le_of_ne hz hn,norm_nonneg z]
    rw [e,sub_self] at q
    exact (mul_pos p t).ne q
  · intro e
    rw [e,sub_self,mul_zero] at q
    nlinarith
#print axioms diskLess
end Signed
