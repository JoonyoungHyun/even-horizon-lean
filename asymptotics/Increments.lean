import Ratios
open Filter Topology
namespace EvenProof
noncomputable section
lemma ph {m : ℕ} (hm : 50 ≤ m) : 0.49 ≤ pe m ∧ pe m ≤ 0.5 :=
  ⟨(record m hm).1,by unfold pe;linarith [(root (by omega : 4 ≤ 2*m)).2.1]⟩
lemma increments (hp : Tendsto pe atTop (𝓝 (1/2))) (j : ℕ) :
    Tendsto (fun m => C (pe m) (m-j)/C (pe m) m) atTop (𝓝 1) ∧
    Tendsto (fun m => (gain m j-evenGain m)/C (pe m) m) atTop (𝓝 (1-(j:ℝ)/4)) := by
  induction j with
  | zero =>
    constructor
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop 50] with m hm
      rw [Nat.sub_zero,div_self (cpos (ph hm).1 (ph hm).2 _).ne']
    · norm_num
      apply (limits hp 0).1.congr'
      filter_upwards [eventually_ge_atTop 50] with m hm
      obtain ⟨l,h⟩ := ph hm
      have t := (identities l h).jump m hm
      rw [(rescale m _ (by exact_mod_cast (by omega : 0 < m))).1] at t
      simp only [Nat.sub_zero,gain,evenGain]
      unfold pe at *
      rw [t,mul_div_cancel_right₀ _ (cpos l h m).ne']
  | succ j ih =>
    obtain ⟨_,b,c⟩ := limits hp (j+1)
    have t := c.mul ih.1
    rw [one_mul] at t
    have r : Tendsto (fun m => C (pe m) (m-(j+1))/C (pe m) m) atTop (𝓝 1) := by
      apply t.congr'
      filter_upwards [eventually_ge_atTop (j+52)] with m hm
      obtain ⟨l,h⟩ := ph (by omega : 50 ≤ m)
      let k := m-(j+1)
      have a : 0 < (k:ℝ) := by exact_mod_cast (by unfold k;omega : 0 < k)
      have e : m-j=k+1 := by unfold k;omega
      rw [e,←(rescale k (pe m) a).2.2]
      have dp : 0 < pe m := by linarith
      have dq : 0 < 1-pe m := by linarith
      have dc := cpos l h m
      change _ * (C (pe m) (k+1) / C (pe m) m) = C (pe m) k / C (pe m) m
      field_simp
      linear_combination C (pe m) m * csucc (pe m) k
    refine ⟨r,?_⟩
    have s := ih.2.sub (b.mul r)
    rw [show 1-(j:ℝ)/4-1/4*1 = 1-((j+1:ℕ):ℝ)/4 by push_cast;ring] at s
    apply s.congr'
    filter_upwards [eventually_ge_atTop (j+52)] with m hm
    obtain ⟨l,h⟩ := ph (by omega : 50 ≤ m)
    let k := m-(j+1)
    have z := (identities l h).b k (by unfold k;omega)
    rw [(rescale _ _ (by exact_mod_cast (by unfold k;omega : 0 < k))).2.1] at z
    have e : m-j=k+1 := by unfold k;omega
    unfold gain
    rw [e,←mul_div_assoc,←sub_div]
    congr 1
    unfold pe k at *
    linarith only [z]
#print axioms increments
end
end EvenProof
