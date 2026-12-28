import Drift
open Filter Topology
namespace EvenProof
noncomputable section
theorem fair : Tendsto pe atTop (𝓝 (1/2)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    let a := max b (0.49:ℝ)
    have l : 0.49 ≤ a := le_max_right _ _
    have u : a < 1/2 := max_lt hb (by norm_num)
    let r := 2*a
    let t := 1/2+2*a*(1-a)
    have rl : 1/2 ≤ r := by unfold r;linarith
    have ru : r < 1 := by unfold r;linarith
    have tl : 0 < t := by unfold t;nlinarith
    have tu : t < 1 := by unfold t;nlinarith [sq_pos_of_pos (sub_pos.mpr u)]
    have e : 0 < (1-r^2)/(2*r) := by
      apply div_pos <;> nlinarith
    have z := (tendsto_pow_atTop_nhds_zero_of_lt_one tl.le tu).eventually (gt_mem_nhds e)
    obtain ⟨N,hN⟩ := eventually_atTop.1 z
    filter_upwards [eventually_ge_atTop (N+50)] with m hm
    apply lt_of_not_ge
    intro bad
    have h : pe m ≤ a := bad.trans (le_max_left _ _)
    have m50 : 50 ≤ m := by omega
    have hp : 0 < pe m := by linarith [(ph m50).1]
    have hq : pe m < 1 := by linarith
    have d : pe m+(1-pe m)*r^2 ≤ t*r := by
      have i := mul_nonneg (sub_nonneg.mpr h) (by nlinarith : 0 ≤ 1-r^2)
      unfold t r at *
      linarith only [i]
    have y := (localized m50 (show pe m = cutoff (2*m) from rfl)).1 (m-9) (by omega) le_rfl
    have v := decay hp hq rl ru.le tl tu.le d (2*(m-9)+1-3) 1
    rw [pow_one] at v
    have f := (payBounds hp hq (by linarith : 0 < r) (d.trans (by nlinarith : t*r ≤ r)) (2*(m-9)+1)).1
    have k := (lt_div_iff₀ (by linarith : 0 < 2*r)).mp (hN (2*(m-9)+1-3) (by omega))
    unfold B at y
    linarith only [k,y,v,f]
  · intro b hb
    filter_upwards [eventually_ge_atTop 50] with m hm
    exact ((root (by omega : 4 ≤ 2*m)).2.1).trans hb
theorem oddFair : Tendsto (fun m => cutoff (2*m+1)) atTop (𝓝 (1/2)) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [eventually_ge_atTop 50,fair.eventually (lt_mem_nhds hb)] with m hm h
    exact lt_trans h (oddExact hm).1
  · intro b hb
    filter_upwards [eventually_ge_atTop 50] with m hm
    exact ((root (by omega : 4 ≤ 2*m+1)).2.1).trans hb
#print axioms fair
#print axioms oddFair
end
end EvenProof
