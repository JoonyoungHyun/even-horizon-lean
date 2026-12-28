import Fair
import Main
open Filter Topology
namespace EvenProof
noncomputable section
theorem threeReturns :
    ∀ᶠ m in atTop, 0 < gain m 4 ∧ gain m 5 < 0 ∧
      evenGain m = w2 (pe m)*gain m 2 + w3 (pe m)*gain m 3 + w4 (pe m)*gain m 4 := by
  have a : Continuous w2 := by unfold w2;fun_prop
  have b : Continuous w3 := by unfold w3;fun_prop
  have c : Continuous w4 := by unfold w4;fun_prop
  have u := (a.tendsto _).comp fair
  have v := (b.tendsto _).comp fair
  have w := (c.tendsto _).comp fair
  rw [show w2 (1/2) = 1/8 by norm_num [w2]] at u
  rw [show w3 (1/2) = 3/32 by norm_num [w3]] at v
  rw [show w4 (1/2) = 9/128 by norm_num [w4]] at w
  have s := Failure.window (B:=fun j m => gain m j) (A:=evenGain) (D:=fun m => C (pe m) m)
    (w:=fun j => if j=2 then w2 ∘ pe else if j=3 then w3 ∘ pe else w4 ∘ pe)
    (by filter_upwards [eventually_ge_atTop 50] with m hm; exact cpos (ph hm).1 (ph hm).2 _)
    (fun j _ _ => (increments fair j).2) u v w
    (by filter_upwards [eventually_ge_atTop 50] with m hm;exact (sandwich hm).1)
    (by filter_upwards [eventually_ge_atTop 50] with m hm;exact (sandwich hm).2.1)
  filter_upwards [eventually_ge_atTop 50,s] with m hm h
  exact ⟨h.1,h.2,(sandwich hm).2.2 h.1 h.2⟩
#print axioms threeReturns
#print axioms oddExact
#print axioms iff_cutoff
#print axioms Failure.cutoff_growth
#print axioms Failure.rounding
end
end EvenProof
