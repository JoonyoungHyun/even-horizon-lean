import Extension.Normalize
open Filter Topology EvenProof
noncomputable section
namespace Signed
theorem gainRatio : Tendsto (fun m => shortB m / C (pe m) m) atTop (𝓝 (102/91)) := by
  have a : Continuous w2 := by unfold w2;fun_prop
  have b : Continuous w3 := by unfold w3;fun_prop
  have c : Continuous w4 := by unfold w4;fun_prop
  have u := (a.tendsto _).comp fair
  have v := (b.tendsto _).comp fair
  have w := (c.tendsto _).comp fair
  rw [show w2 (1/2) = 1/8 by norm_num [w2]] at u
  rw [show w3 (1/2) = 3/32 by norm_num [w3]] at v
  rw [show w4 (1/2) = 9/128 by norm_num [w4]] at w
  have d := ((u.add v).add w).const_sub 1
  have t := (((u.mul (increments fair 2).2).add (v.mul (increments fair 3).2)).add
    (w.mul (increments fair 4).2)).div d (by norm_num)
  have z := t.add (increments fair 0).2
  norm_num at z
  apply z.congr'
  filter_upwards [threeReturns,d.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1-(1/8+3/32+9/128)))] with m h l
  simp only [Function.comp_def] at *
  rw [←eq_sub_iff_add_eq,div_eq_iff l.ne']
  change _ = (gain m 0/C (pe m) m - (gain m 0-evenGain m)/C (pe m) m)*_
  rw [←sub_div,sub_sub_cancel,h.2.2]
  ring
#print axioms gainRatio
end Signed
