import Extension.DensityTail
import Extension.Rounding
open Filter Topology Real Set Failure
noncomputable section
namespace Signed
def truncH (a : ℕ → ℝ) (w : ℝ) := ∑ i ∈ Finset.range 353, a i*w^i
def truncD (a : ℕ → ℝ) (w : ℝ) := ∑ i ∈ Finset.range 353, a i*i*w^(i-1)
structure TaylorData (c : IJ → ℝ) (a : ℕ → ℝ) : Prop where
  bound : ∀ i, |a i| ≤ 10^46/2^i
  value : ∀ w ∈ Ioc (0:ℝ) (6/5), HasSum (fun i : ℕ => a i*w^i) (H c w)
  derivs : ∀ w ∈ Ioc (0:ℝ) (6/5), HasSum (fun i : ℕ => a i*i*w^(i-1)) (deriv (H c) w)
  cont : ∀ w ∈ Ioc (0:ℝ) (6/5), ContinuousAt (H c) w
structure Boxes (a : ℕ → ℝ) (p b l r : ℝ) : Prop where
  ap : 0 < p
  al : p < l
  lr : l < r
  rb : r < b
  endpt : b ≤ 6/5
  pos : ∀ w ∈ Ioc 0 p, tail0/(1-3/5) < truncH a w
  dec : ∀ w ∈ Ioo p b, truncD a w < -(tail1/(1-ratio1))
  left : tail0/(1-3/5) < truncH a l
  right : truncH a r < -(tail0/(1-3/5))
theorem fromBoxes {a : ℕ → ℝ} {c : IJ → ℝ} {p b l r : ℝ}
    (t : TaylorData c a) (q : Boxes a p b l r) : Certificate c p b l r := by
  have e (w : ℝ) (hw : w ∈ Ioc 0 (6/5:ℝ)) : |H c w-truncH a w| ≤ tail0/(1-3/5) := by
    apply densityTail t.bound (by rw [abs_of_pos hw.1];exact hw.2)
    simpa only [Nat.add_comm 353,truncH] using (hasSum_nat_add_iff' 353).mpr (t.value w hw)
  have pl := q.ap.trans q.al
  have pr := pl.trans q.lr
  have re := q.rb.le.trans q.endpt
  have le := q.lr.le.trans re
  refine ⟨q.ap,q.al,q.lr,q.rb,fun w h => t.cont w ⟨h.1,h.2.le.trans q.endpt⟩,?_,?_,?_,?_⟩
  · intro w h
    linarith [(abs_le.mp (e w ⟨h.1,h.2.trans (q.al.le.trans le)⟩)).1,q.pos w h]
  · intro w h
    have u : w ∈ Ioc (0:ℝ) (6/5) := ⟨q.ap.trans h.1,h.2.le.trans q.endpt⟩
    have j : |deriv (H c) w-truncD a w| ≤ tail1/(1-ratio1) := by
      apply derivativeTail t.bound (by rw [abs_of_pos u.1];exact u.2)
      have k := (hasSum_nat_add_iff' 353).mpr (t.derivs w u)
      simpa only [Nat.add_comm 353,show ∀ i : ℕ, i+353-1=352+i by intro i;omega,
        Nat.cast_add,Nat.cast_ofNat,add_comm (353:ℝ),truncD] using k
    linarith [(abs_le.mp j).2,q.dec w h]
  · linarith [(abs_le.mp (e l ⟨pl,le⟩)).1,q.left]
  · linarith [(abs_le.mp (e r ⟨pr,re⟩)).2,q.right]
#print axioms fromBoxes
end Signed
