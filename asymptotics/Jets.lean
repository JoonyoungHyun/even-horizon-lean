import Closure
namespace Failure
theorem jets {C y G P f D U V : ℝ} (hy : 0 < y) (hf : 0 < f)
    (root : y*G*(5-P)=1/2) (scale : y^2=2*C^2) (norm : y*G*f=C)
    (first : (G*(5-P)*(1+2*y^2)-y)*D + y^2*G*(16-24*P)-12*y=0)
    (second : (G*(5-P)*(1+2*y^2)-y)*(U-V) +
      (-1+((1/8)*2+(3/32)*3+(9/128)*4)/4)/(1-1/8-3/32-9/128)=0) :
    D = 416*C^3/f ∧ U-V = 204*y/91 ∧ (2*C/y)*(U-V)-C/2 = 725*C/182 := by
  have h : 2*y*(G*(5-P)*(1+2*y^2)-y)=1 := by
    linear_combination (2+4*y^2)*root
  have e : U-V = 204*y/91 := by
    linear_combination 2*y*second - (U-V)*h
  refine ⟨(eq_div_iff hf.ne').mpr ?_,e,?_⟩
  · have a : D = 208*y^3*G := by
      linear_combination 2*y*first - D*h - 48*y^2*root
    rw [a]
    linear_combination 208*y^2*norm + 208*C*scale
  · rw [e]
    field_simp
    ring
#print axioms jets
end Failure
