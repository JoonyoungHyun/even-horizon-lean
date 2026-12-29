import Extension.Band
open MeasureTheory Real Set Filter Topology Failure
noncomputable section
namespace Signed
def env (z : ℝ) (f : ℝ → ℝ) (x : ℝ) := if x ≤ z then f x else -|f x|
structure Crossing (f : ℝ → ℝ) (z u : ℝ) : Prop where
  pos : 0 < z
  after : z < u
  zero : ∀ x ≤ 0, f x = 0
  cont : ∀ x ∈ Ioo 0 u, ContinuousAt f x
  first : ∀ x ∈ Ioo 0 z, 0 < f x
  root : f z = 0
  neg : ∀ x ∈ Ioo z u, f x < 0

variable {f : ℝ → ℝ} {d : ℕ} {z u : ℝ}
lemma slopeC (d : ℕ) : Continuous (slope d) := by unfold slope;fun_prop
lemma below (hd : 0 < d) (h : Crossing f z u) (a : ℝ) (ha : a < slope d z) :
    ∃ r, a < r ∧ 0 < r ∧ r < slope d z ∧ LocalSign volume X (env z f) d r := by
  obtain ⟨i,j,hij,b⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (lt_mem_nhds h.pos) ((slopeC d).continuousAt.preimage_mem_nhds (lt_mem_nhds ha)))
  obtain ⟨p,ip,pz⟩ := exists_between hij.1
  have px := b (show p ∈ Ioo i j from ⟨ip,pz.trans hij.2⟩)
  have hp : 0 < p := px.1
  refine ⟨slope d p,px.2,slope_pos hd hp,slope_mono hd pz,?_⟩
  obtain ⟨l,hl,lp⟩ := exists_between hp
  apply localSignOf hd hl lp pz
  · apply (h.cont p ⟨hp,pz.trans h.after⟩).congr
    filter_upwards [gt_mem_nhds pz] with x hx
    exact (if_pos (show x ≤ z from le_of_lt hx)).symm
  · rw [env,if_pos pz.le]
    exact h.first p ⟨hp,pz⟩
  · intro x hx
    rw [env,if_pos (hx.trans h.pos.le),h.zero x hx]
  · intro x hx
    rw [env,if_pos hx.2.le]
    exact (h.first x ⟨hl.trans hx.1,hx.2⟩).le
lemma above (hd : 0 < d) (h : Crossing f z u) (a : ℝ) (ha : slope d z < a) :
    ∃ r, slope d z < r ∧ r < a ∧ LocalSign volume X (fun x => -f x) d r := by
  obtain ⟨i,j,hij,b⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem (gt_mem_nhds h.after) ((slopeC d).continuousAt.preimage_mem_nhds (gt_mem_nhds ha)))
  obtain ⟨p,zp,pj⟩ := exists_between hij.2
  have px := b (show p ∈ Ioo i j from ⟨hij.1.trans zp,pj⟩)
  have pu : p < u := px.1
  refine ⟨slope d p,slope_mono hd zp,px.2,?_⟩
  exact localSignOf hd h.pos zp pu (h.cont p ⟨h.pos.trans zp,pu⟩).neg
    (neg_pos.mpr (h.neg p ⟨zp,pu⟩)) (fun x hx => neg_eq_zero.mpr (h.zero x hx))
    (fun x hx => (neg_pos.mpr (h.neg x hx)).le)
lemma weighted {m : ℕ} (hd : 0 < d) (k : ℕ) (hi : Integrable (fun x => X x^m*f x)) :
    Integrable (ker X (fun x => 1-X x^d) f m k) := by
  have me : Measurable (fun x => (1-X x^d)^k) := by have := xm;fun_prop
  have t := hi.bdd_mul me.aestronglyMeasurable (by
    refine ⟨1,?_⟩
    intro x
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_pos (sub_pos.mpr (xpow hd x)) k).le]
    exact pow_le_one₀ (sub_pos.mpr (xpow hd x)).le (sub_le_self _ (pow_pos (xp x) d).le))
  simp only [mul_comm ((1-X _^d)^k)] at t
  exact t
lemma envInt {m : ℕ} (z : ℝ) (hi : Integrable (fun x => X x^m*f x)) :
    Integrable (fun x => X x^m*env z f x) := by
  have t := Integrable.piecewise (s:=Iic z) measurableSet_Iic hi.integrableOn hi.abs.neg.integrableOn
  apply t.congr
  filter_upwards with x
  by_cases h : x ≤ z
  · simp [piecewise,env,h]
  · simp [piecewise,env,h,abs_mul,abs_of_pos (xp x)]
#print axioms below
#print axioms above
#print axioms envInt
end Signed
