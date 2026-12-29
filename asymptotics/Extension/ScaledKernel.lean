import Extension.KernelBound
open Real
noncomputable section
namespace Signed
lemma scaledKernel (i j : ℕ) {w : ℝ} (p : 0 < w) :
    w*K i j (w^2) ≤ (1/4:ℝ)^j*w^(i+2*j)/Gamma (((i:ℝ)+1)/2+j) := by
  apply le_trans (mul_le_mul_of_nonneg_left (kernelBound i j (by positivity : 0 < w^2)) p.le)
  rw [power,Set.indicator_of_mem (Set.mem_Ioi.mpr (by positivity : 0 < w^2))]
  have e : w*(w^2)^(((i:ℝ)+1)/2+j-1) = w^(i+2*j) := by
    rw [←rpow_natCast_mul p.le,←rpow_natCast w (i+2*j),mul_comm,←rpow_add_one p.ne']
    push_cast
    ring_nf
  rw [←e]
  exact le_of_eq (by ring)
#print axioms scaledKernel
end Signed
