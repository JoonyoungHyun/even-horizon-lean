import Closure
open EvenProof
noncomputable section
namespace Signed
set_option maxHeartbeats 12000000
def mass (p : ℝ) (j : ℕ) := ((j:ℝ)+1)*C p j
def bias (p : ℝ) := 1-2*p
def maj (p : ℝ) : ℕ → ℝ
  | 0 => 1/2
  | j+1 => maj p j + bias p * mass p j / 2
def da (p : ℝ) := 1/(1-p)^2
def db (p : ℝ) := 5-8/p+4/p^2
def common (p v : ℝ) := bias p * (da p * v + db p * (1-v))
def evenR (p x : ℝ) := (da p-db p)/2 + bias p/(p*(2*x-1)) +
  (p^2-4*p+2)/(p*(1-p)*(1+x))
def oddR (p x : ℝ) := (da p-db p)/2 - bias p/(2*(1-p)*(2*x-1)) +
  6*(1-p)/(x+2) - (4*p^3-11*p^2+11*p-3)/(p*(1-p)*(x+1))
variable {p : ℝ}
lemma convStep (hp : 0 < p) (hq : p < 1) {x : ℝ} (hx : 2 ≤ x) :
    oddR p x - evenR p x = J x p / (x+1) := by
  have a : 0 < 1-p := by linarith
  have b : 0 < 2*x-1 := by linarith
  unfold oddR evenR bias J jump EvenProof.H
  rw [add_comm (1:ℝ) x]
  field_simp
  ring
lemma rationalStep (hp : 0 < p) (hq : p < 1) {x : ℝ} (hx : 2 ≤ x) :
    bias p^2*(da p-db p)*(x+1)/2 +
    (4*x+2)*(p*(1-p))*evenR p (x+1) - (x+1)*evenR p x = KA x p := by
  have a : 0 < 1-p := by linarith
  have b : 0 < 2*x-1 := by linarith
  have d : 0 < 2*(x+1)-1 := by linarith
  unfold evenR bias da db KA ka EvenProof.H
  rw [show 1+(x+1)=x+2 by ring,add_comm (1:ℝ) x]
  field_simp
  ring
lemma oddTwo (lo : 0.49 ≤ p) (hi : p ≤ 0.5) :
    B (pay p) p 2 = common p (maj p 2) + mass p 2*oddR p 2 := by
  have a : 0 < 1-p := by linarith
  have b : 0 < p := by linarith
  rw [two lo hi]
  norm_num [common,maj,mass,C,Nat.centralBinom,Nat.choose,oddR,da,db,bias]
  field_simp
  ring
#print axioms oddTwo
end Signed
