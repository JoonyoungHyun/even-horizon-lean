import Extension.Parts
import Extension.Closed
open Filter Topology EvenProof
noncomputable section
namespace Signed
def Vint (p : ℝ) (n : ℕ) := 1/2 + n * beta n * I (bias p) (n-1)
lemma majority (p : ℝ) (n : ℕ) : maj p n = Vint p n := by
  induction n with
  | zero => simp [maj,Vint]
  | succ n ih =>
    rw [maj,ih,mass_closed]
    unfold Vint
    rw [beta_step,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    cases n with
    | zero =>
      simp [I]
      ring
    | succ k =>
      rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
      have d : (k:ℝ)+1+1 ≠ 0 := by positivity
      rw [show ((k:ℝ)+1+1)*(beta (k+1)*(((k:ℝ)+1+1/2)/(k+1+1))) =
        beta (k+1)*((k:ℝ)+1+1/2) by field_simp;ring]
      linear_combination -(beta (k+1))/2 * ibp (bias p) k
def analyticA (p : ℝ) (n : ℕ) :=
  common p (Vint p n) + beta n * (1-bias p ^ 2)^n * evenR p n
def analyticB (p : ℝ) (n : ℕ) :=
  common p (Vint p n) + beta n * (1-bias p ^ 2)^n * oddR p n
lemma closedGains {p : ℝ} (lo : 0.49 ≤ p) (hi : p ≤ 0.5) (n : ℕ) (h : 2 ≤ n) :
    A (pay p) p n = analyticA p n ∧ B (pay p) p n = analyticB p n := by
  simpa only [majority,mass_closed,analyticA,analyticB] using gains lo hi n h
theorem exactOdd (n : ℕ) (h : 50 ≤ n) : analyticB (cutoff (2*n+1)) n = 0 := by
  have v := oddExact h
  have lo := (ph h).1.trans v.1.le
  have hi : cutoff (2*n+1) ≤ 0.5 := by linarith [(root (by omega : 4 ≤ 2*n+1)).2.1]
  exact (closedGains lo hi n (by omega)).2.symm.trans v.2
theorem exactEven :
    ∀ᶠ m in atTop, analyticA (pe m) m =
      w2 (pe m)*analyticB (pe m) (m-2) + w3 (pe m)*analyticB (pe m) (m-3) +
        w4 (pe m)*analyticB (pe m) (m-4) := by
  filter_upwards [eventually_ge_atTop 50,threeReturns] with m hm e
  have z := closedGains (ph hm).1 (ph hm).2
  rw [←(z m (by omega)).1,←(z (m-2) (by omega)).2,←(z (m-3) (by omega)).2,
      ←(z (m-4) (by omega)).2]
  exact e.2.2
#print axioms majority
#print axioms exactOdd
#print axioms exactEven
end Signed
