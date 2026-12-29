import Extension.Slices
open Filter Topology
noncomputable section
namespace Signed
abbrev P2 := ℂ × ℂ
abbrev P3 := P2 × ℂ
def tri (F : P3 → ℂ) (z : P3) := (z.1,z.2-F z)
lemma triInvertible {F : P3 → ℂ} {x : P3} (h : AnalyticAt ℂ F x)
    (d : ‖deriv (fun w => F (x.1,w)) x.2‖ < 1) :
    ∃ i : P3 ≃L[ℂ] P3, fderiv ℂ (tri F) x = i.toContinuousLinearMap := by
  let L := fderiv ℂ F x
  have a : HasDerivAt (fun w : ℂ => (x.1,w)) (0,1) x.2 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have v : HasDerivAt (fun w => F (x.1,w)) (L (0,1)) x.2 :=
    h.differentiableAt.hasFDerivAt.comp_hasDerivAt x.2 a
  rw [v.deriv] at d
  have z : 1-L (0,1) ≠ 0 := sub_ne_zero.mpr (by intro e;rw [←e,norm_one] at d;exact lt_irrefl _ d)
  let M := (ContinuousLinearMap.fst ℂ P2 ℂ).prod ((ContinuousLinearMap.snd ℂ P2 ℂ)-L)
  have eq : HasFDerivAt (tri F) M x := hasFDerivAt_fst.prodMk
    (hasFDerivAt_snd.sub h.differentiableAt.hasFDerivAt)
  have inj : Function.Injective M := by
    intro p q t
    have u : M (p-q) = 0 := by rw [map_sub,t,sub_self]
    have aux (r : P3) (hr : M r = 0) : r = 0 := by
      have j : r.1 = 0 := congrArg Prod.fst hr
      have k : r.2-L r = 0 := congrArg Prod.snd hr
      have e : r.2 • ((0,1) : P3) = r := by
        apply Prod.ext
        · simp [j]
        · simp
      have w : r.2 * (1-L (0,1)) = 0 := by
        rw [mul_sub,mul_one,←smul_eq_mul,←map_smul,e,k]
      exact Prod.ext j ((mul_eq_zero.mp w).resolve_right z)
    exact sub_eq_zero.mp (aux _ u)
  have b : Function.Bijective M.toLinearMap :=
    ⟨inj,LinearMap.injective_iff_surjective.mp inj⟩
  exact ⟨(LinearEquiv.ofBijective M.toLinearMap b).toContinuousLinearEquiv,eq.fderiv⟩
#print axioms triInvertible
end Signed
