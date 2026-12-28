import Returns
import Parity
open Filter Topology
namespace EvenProof
noncomputable section
def pe (m : ℕ) := cutoff (2*m)
theorem sandwich {m : ℕ} (hm : 50 ≤ m) :
    (gain m 4 ≤ 0 → gain m 4 + w2 (pe m)*(gain m 2-gain m 4) +
      w3 (pe m)*(gain m 3-gain m 4) ≤ evenGain m) ∧
    (0 ≤ gain m 5 → evenGain m ≤ gain m 5 + w2 (pe m)*(gain m 2-gain m 5) +
      w3 (pe m)*(gain m 3-gain m 5) + w4 (pe m)*(gain m 4-gain m 5)) ∧
    (0 < gain m 4 → gain m 5 < 0 → evenGain m =
      w2 (pe m)*gain m 2 + w3 (pe m)*gain m 3 + w4 (pe m)*gain m 4) := by
  have lo : 0.49 ≤ pe m := (record m hm).1
  have hi : pe m ≤ 0.5 := by unfold pe;linarith [(root (by omega : 4 ≤ 2*m)).2.1]
  have g := gainBounds hm lo hi (identities lo hi)
  have inc (j : ℕ) (a : 2 ≤ j) (b : j ≤ 4) : gain m (j+1) ≤ gain m j := by
    have z := g.low (m-(j+1)) (by omega) (by omega)
    rw [show m-(j+1)+1=m-j by omega] at z
    unfold gain
    unfold pe at *
    linarith [g.pos]
  have i2 := inc 2 le_rfl (by decide)
  have i3 := inc 3 (by decide) (by decide)
  have i4 := inc 4 (by decide) le_rfl
  have t := prefixBound hm (show cutoff (2*m) ≤ pe m from le_rfl) hi
    (m-5) (by omega) (by omega) (2*(m-4)) (by omega) (by omega)
  have l : 0 ≤ pe m := by linarith
  have h : pe m ≤ 1 := by linarith
  rw [decompose hm (show pe m = cutoff (2*m) from rfl)]
  refine ⟨?_,?_,?_⟩
  · intro n
    have u := fourMono l h (max 0 (gain m 1)) (le_max_right 0 (gain m 2))
      (le_max_right 0 (gain m 3)) (le_max_right 0 (gain m 4)) (fun i => n.trans (t i).1)
    rw [fourConst,sub_self,mul_zero,add_zero] at u
    exact u
  · intro n
    have u := fourMono l h (max 0 (gain m 1)) (max_le (n.trans (i4.trans (i3.trans i2))) le_rfl)
      (max_le (n.trans (i4.trans i3)) le_rfl) (max_le (n.trans i4) le_rfl)
      (fun i => (t i).2.trans (max_le n le_rfl))
    rw [fourConst] at u
    exact u
  · intro a b
    have e : Y (pay (pe m)) (pe m) (2*(m-4)) = fun _ => 0 := by
      funext i
      exact le_antisymm ((t i).2.trans (max_le le_rfl b.le)) (t i).1
    rw [e,fourConst,max_eq_right (a.le.trans (i3.trans i2)),max_eq_right (a.le.trans i3),max_eq_right a.le]
    ring
#print axioms sandwich
end
end EvenProof
