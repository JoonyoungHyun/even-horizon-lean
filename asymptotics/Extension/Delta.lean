import Extension.Frullani
import Extension.Kernels
open MeasureTheory Real Set Filter Topology
noncomputable section
namespace Signed
lemma halfStep (m s : ℝ) (hs : 0 < s) :
    2 * (tilt m L s - tilt (m+1) L s) =
      diff m (m+1/2) s - diff (m+1/2) (m+1) s := by
  simp only [diff,tilt,L,if_pos hs]
  rw [show -(m+1/2)*s = -m*s + -s/2 by ring,
    show -(m+1)*s = -m*s + (-s/2 + -s/2) by ring,exp_add,exp_add,exp_add]
  have p := exp_pos (-s/2)
  field_simp
  ring
lemma corr_restrict (m : ℝ) : corr m = ∫ s in Ioi 0, tilt m L s := by
  rw [←integral_indicator measurableSet_Ioi]
  unfold corr
  apply integral_congr_ae
  filter_upwards with s
  by_cases h : 0 < s
  · rw [indicator_of_mem (mem_Ioi.mpr h)]
  · simp [tilt,L,h]
lemma delta {m : ℝ} (h : 0 < m) :
    2*(corr m - corr (m+1)) = log ((m+1/2)/m) - log ((m+1)/(m+1/2)) := by
  obtain ⟨a,b⟩ := frullani h (by linarith : m ≤ m+1/2)
  obtain ⟨c,d⟩ := frullani (by linarith : 0 < m+1/2) (by linarith : m+1/2 ≤ m+1)
  rw [←b,←d,←integral_sub a c,corr_restrict,corr_restrict,
    ←integral_sub (corrLap h).1.int.integrableOn (corrLap (by linarith : 0 < m+1)).1.int.integrableOn,
    ←integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi (fun s hs => halfStep m s hs)
lemma vanishes : Tendsto (fun n : ℕ => corr n) atTop (𝓝 0) := by
  have z : Tendsto (fun n : ℕ => 1 / (4*(n:ℝ))) atTop (𝓝 0) := by
    simp only [one_div,mul_inv_rev]
    simpa using (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.mul_const (4:ℝ)⁻¹
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (corrLap (by exact_mod_cast hn : 0 < (n:ℝ))).2.1
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact (corrLap (by exact_mod_cast hn : 0 < (n:ℝ))).2.2
#print axioms delta
#print axioms vanishes
end Signed
