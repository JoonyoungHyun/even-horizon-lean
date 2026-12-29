import Extension.Entry
open Real
noncomputable section
namespace Signed
namespace Scaled
def trial (t x : ℝ) := (1-t*x)/2
def index (t : ℝ) := (t^2)⁻¹
def mass0 (t g x : ℝ) := t*(1-(t*x)^2)^(index t)/(√π*exp g)
def vote (t g x : ℝ) := 1/2+x*(∫ s in (0:ℝ)..1, (1-(t*x*s)^2)^(index t-1))/(√π*exp g)
lemma param {m : ℕ} (hm : 0 < m) (p : ℝ) :
    let x := √(m:ℝ)*bias p
    trial (t m) x = p ∧ index (t m) = (m:ℝ) ∧
    mass0 (t m) (corr m) x = mass p m ∧ vote (t m) (corr m) x = maj p m := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast hm
  have bp := beta_pos m
  have a : t m * (√(m:ℝ)*bias p) = bias p := by
    rw [t,rpow_neg mp.le,←sqrt_eq_rpow,inv_mul_cancel_left₀ (sqrt_pos.mpr mp).ne']
  have b : index (t m) = (m:ℝ) := by rw [index,tsq mp,inv_inv]
  have q : √π*exp (corr m) = (√(m:ℝ)*beta m)⁻¹ := by
    rw [correction_identity hm,exp_neg,exp_log (by positivity),sqrt_mul pi_pos.le]
    field_simp
    ring
  refine ⟨?_,b,?_,?_⟩
  · rw [trial,a,bias];ring
  · rw [mass0,a,b,q,mass_closed,rpow_natCast,t,rpow_neg mp.le,←sqrt_eq_rpow]
    field_simp
    ring
  · have k : (m:ℝ)-1=↑(m-1) := by rw [Nat.cast_sub hm,Nat.cast_one]
    rw [vote,a,b,q,k,majority,Vint]
    simp_rw [rpow_natCast]
    have e1 := intervalIntegral.mul_integral_comp_mul_left (a:=0) (b:=1)
      (f:=fun s : ℝ => (1-s^2)^(m-1)) (c:=bias p)
    rw [mul_zero,mul_one] at e1
    rw [I,←e1,div_inv_eq_mul]
    linear_combination (bias p*beta m*(∫ s in (0:ℝ)..1, (1-(bias p*s)^2)^(m-1)))*sq_sqrt mp.le
#print axioms param
end Scaled
end Signed
