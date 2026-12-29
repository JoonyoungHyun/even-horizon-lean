import Extension.Locate
open MeasureTheory Real Set Filter Topology Failure
noncomputable section
namespace Signed
theorem exactRounding {ε d M : ℕ} {c : IJ → ℝ} {z u : ℝ} (hd : 0 < d)
    (hc : Small c) (series : Expansion ε M c)
    (sign : Crossing (fun s => rho c s / 2) z u) :
    ∃ r > slope d z, ∀ᶠ m in atTop,
      let v := interp d m z (fun s => rho c s/2)
      StrictAntiOn v (Icc 0 (ray r m)) ∧
      ∃ x ∈ Ioo 0 (ray r m : ℝ), v x = 0 ∧
        Failure.K d (deficit ε) m = ⌊x⌋₊+1 ∧
        (∀ j : ℕ, j ≤ ⌊x⌋₊ → 0 ≤ signed d (deficit ε) j m) ∧
        signed d (deficit ε) (⌊x⌋₊+1) m < 0 := by
  let f := fun s => rho c s / 2
  have ha (m : ℕ) (hm : max 26 M ≤ m) : deficit ε m = ∫ s, X s^m*f s := by
    rw [stoppingLap hc series hm]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : 0 < x
    · simp [X,f,h]
    · simp [f,support c (le_of_not_gt h)]
  have hi (m : ℕ) (hm : max 26 M ≤ m) : Integrable (fun s => X s^m*f s) := by
    by_contra n
    have pos : 0 < deficit ε m :=
      sub_pos.mpr (EvenProof.root (by omega : 4 ≤ 2*m+ε)).2.1
    rw [ha m hm,integral_undef n] at pos
    exact lt_irrefl _ pos
  obtain ⟨r,hr,s⟩ := eventualSigns hd sign hi
  refine ⟨r,hr,?_⟩
  filter_upwards [s,eventually_ge_atTop (max 26 M)] with m q hm
  have e (j : ℕ) : interp d m z f j = signed d (deficit ε) j m / W d z ^ j := by
    rw [interpNat hd,transform ha d (fun n hn k => weighted hd k (hi n hn)) j m hm]
    rfl
  have p := e 0
  rw [Nat.cast_zero,pow_zero,div_one,signed] at p
  have a : 0 < interp d m z f 0 := p.symm ▸
    (show 0 < deficit ε m from sub_pos.mpr (EvenProof.root (by omega : 4 ≤ 2*m+ε)).2.1)
  obtain ⟨x,hx,rt,b,n⟩ := locate (interpCont hd (hi m hm) z _) q.1 a q.2 e hd
  have t := rangeK b n
  exact ⟨q.1,x,hx,rt,by omega,b,n⟩
#print axioms exactRounding
end Signed
