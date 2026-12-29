import Extension.Correction
open MeasureTheory Real Set
noncomputable section
namespace Signed
def K (i : ℕ) : ℕ → ℝ → ℝ
  | 0 => power ((i+1:ℝ)/2)
  | j+1 => conv (K i j) L
def family (n : IJ) := K n.1 n.2
lemma basis {m : ℝ} (hm : 0 < m) (i j : ℕ) :
    Lap m (K i j) ((t m)^(i+1) * corr m ^ j) := by
  induction j with
  | zero =>
    rw [K,pow_zero,mul_one,t,←rpow_mul_natCast hm.le,show -(1/2:ℝ)*↑(i+1) = -((i+1:ℝ)/2) by push_cast;ring]
    exact powerLap hm (by positivity)
  | succ j ih =>
    rw [K,pow_succ (corr m),←mul_assoc]
    exact ih.mul (corrLap hm).1
def rho (c : IJ → ℝ) := density c family
lemma seriesLap {c : IJ → ℝ} (hc : Small c) {m : ℝ} (hm : 25 < m) :
    HasSum (fun n => c n * term (t m) (corr m) n) (∫ s, tilt m (rho c) s) := by
  obtain ⟨a,b,d,e⟩ := range hm
  have h (n : IJ) := basis (by linarith : 0 < m) n.1 n.2
  exact exchange (μ:=volume) (K:=family) (w:=fun s => exp (-m*s)) a.le b d e hc
    (fun n s => mul_nonneg (exp_pos _).le ((h n).pos s)) (fun n => (h n).int) (fun n => (h n).val)
lemma support (c : IJ → ℝ) {s : ℝ} (hs : s ≤ 0) : rho c s = 0 := by
  have z (n : IJ) : family n s = 0 := (basis (by norm_num : (0:ℝ)<1) n.1 n.2).zero s hs
  simp [rho,density,z]
def Expansion (ε M : ℕ) (c : IJ → ℝ) :=
  ∀ m ≥ M, HasSum (fun n => c n * term (t m) (corr m) n) (2 * Failure.deficit ε m)
theorem stoppingLap {ε M : ℕ} {c : IJ → ℝ} (hc : Small c) (h : Expansion ε M c)
    {m : ℕ} (hm : max 26 M ≤ m) :
    Failure.deficit ε m = ∫ s, (exp (-s))^m * (rho c s / 2) := by
  have q := (seriesLap hc (by exact_mod_cast (by omega : 25 < m) : (25:ℝ) < m)).unique (h m (by omega))
  have e (s : ℝ) : exp (-s)^m * (rho c s / 2) = tilt m (rho c) s / 2 := by
    rw [←exp_nat_mul,tilt,show (m:ℝ)* -s = -↑m*s by ring]
    ring
  simp_rw [e]
  rw [integral_div,q]
  ring
#print axioms basis
#print axioms seriesLap
#print axioms stoppingLap
end Signed
