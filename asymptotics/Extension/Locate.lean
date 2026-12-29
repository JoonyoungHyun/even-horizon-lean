import Extension.Anti
open MeasureTheory Real Set Filter Topology Failure
noncomputable section
namespace Signed
variable {d m : ℕ} {f : ℝ → ℝ} {z u : ℝ}
lemma eventualSigns (hd : 0 < d) (h : Crossing f z u) {M : ℕ}
    (i : ∀ m ≥ M, Integrable (fun s => X s^m*f s)) :
    ∃ r > slope d z, ∀ᶠ m in atTop, StrictAntiOn (interp d m z f) (Icc 0 (ray r m)) ∧
      interp d m z f (ray r m) < 0 := by
  obtain ⟨p,⟨zp,pu⟩,g⟩ := shoulder hd h
  have l := h.pos.trans zp
  have r := slope_pos hd l
  have q : LocalSign volume X (fun s => -f s) d (slope d p) :=
    localSignOf hd h.pos zp pu (h.cont p ⟨l,pu⟩).neg
      (neg_pos.mpr (h.neg p ⟨zp,pu⟩)) (fun x hx => neg_eq_zero.mpr (h.zero x hx))
      (fun x hx => (neg_pos.mpr (h.neg x hx)).le)
  have auxi (m : ℕ) (hm : M ≤ m) := auxInt hd z (i m hm)
  have negi (m : ℕ) (hm : M ≤ m) : Integrable (fun s => X s^m*(-f s)) := by
    simp only [mul_neg];exact (i m hm).neg
  have t := gap_pos (local_gap hd xp (xpow hd) r auxi g) (by
    filter_upwards [eventually_ge_atTop M] with m hm;exact weighted hd _ (auxi m hm))
  have v := gap_pos (local_gap hd xp (xpow hd) r negi q) (by
    filter_upwards [eventually_ge_atTop M] with m hm;exact weighted hd _ (negi m hm))
  refine ⟨slope d p,slope_mono hd zp,?_⟩
  filter_upwards [t,v,eventually_ge_atTop M] with m a b hm
  constructor
  · apply anti hd h (i m hm) (Nat.cast_nonneg _)
    rw [interpNat hd]
    exact div_pos a (pow_pos (wp hd z) _)
  · rw [interpNat hd]
    apply div_neg_of_neg_of_pos _ (pow_pos (wp hd z) _)
    simp only [Failure.ker,mul_neg,neg_mul,integral_neg,neg_pos] at b
    exact b
lemma locate {v : ℝ → ℝ} {k : ℕ} (c : ContinuousOn v (Icc 0 k))
    (a : StrictAntiOn v (Icc 0 k)) (p : 0 < v 0) (n : v k < 0)
    {s : ℕ → ℝ} (e : ∀ j : ℕ, v j = s j / W d z ^ j) (hd : 0 < d) :
    ∃ x ∈ Ioo 0 (k:ℝ), v x = 0 ∧ (∀ j : ℕ, j ≤ ⌊x⌋₊ → 0 ≤ s j) ∧ s (⌊x⌋₊+1) < 0 := by
  obtain ⟨x,hx,t⟩ := intermediate_value_Icc' (Nat.cast_nonneg k) c
    (show (0:ℝ) ∈ Icc (v k) (v 0) from ⟨n.le,p.le⟩)
  have xx := lt_of_le_of_ne hx.1 (by intro h;exact p.ne (t.symm.trans (congrArg v h.symm)))
  have xk := lt_of_le_of_ne hx.2 (by intro h;rw [←h,t] at n;exact lt_irrefl (0:ℝ) n)
  refine ⟨x,⟨xx,xk⟩,t,?_,?_⟩
  · intro j hj
    have l := (Nat.cast_le.mpr hj).trans (Nat.floor_le xx.le)
    have b := a.antitoneOn (show (j:ℝ) ∈ Icc 0 (k:ℝ) from ⟨Nat.cast_nonneg _,l.trans hx.2⟩) hx l
    rw [t,e,le_div_iff₀ (pow_pos (wp hd z) _),zero_mul] at b
    exact b
  · have j := (Nat.floor_lt xx.le).mpr xk
    have b := a hx (show ((⌊x⌋₊+1:ℕ):ℝ) ∈ Icc 0 (k:ℝ) from
      ⟨Nat.cast_nonneg _,Nat.cast_le.mpr j⟩) (by push_cast;exact Nat.lt_floor_add_one x)
    rw [t,e,div_lt_iff₀ (pow_pos (wp hd z) _),zero_mul] at b
    exact b
#print axioms eventualSigns
#print axioms locate
end Signed
