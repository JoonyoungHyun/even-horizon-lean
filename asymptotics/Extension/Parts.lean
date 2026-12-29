import Extension.Mass
open MeasureTheory Real
noncomputable section
namespace Signed
def I (z : ℝ) (n : ℕ) := ∫ x in (0:ℝ)..z, (1-x^2)^n
lemma ibp (z : ℝ) (n : ℕ) :
    (2*((n:ℝ)+1)+1)*I z (n+1) - 2*(n+1:ℝ)*I z n = z*(1-z^2)^(n+1) := by
  let f := fun x : ℝ => x*(1-x^2)^(n+1)
  let g := fun x : ℝ => (2*((n:ℝ)+1)+1)*(1-x^2)^(n+1) - 2*(n+1:ℝ)*(1-x^2)^n
  have d (x : ℝ) : HasDerivAt f (g x) x := by
    have i := hasDerivAt_id' x
    have v := i.mul (((i.pow 2).const_sub 1).pow (n+1))
    convert v using 1
    unfold g
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,pow_succ]
    ring
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=z) (fun x _ => d x)
    ((show Continuous g by unfold g;fun_prop).intervalIntegrable _ _)
  unfold g f at e
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous (fun x : ℝ => (2*((n:ℝ)+1)+1)*(1-x^2)^(n+1))).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun x : ℝ => 2*(n+1:ℝ)*(1-x^2)^n)).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,zero_mul,sub_zero] at e
  exact e
#print axioms ibp
end Signed
