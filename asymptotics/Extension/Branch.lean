import Extension.Entry
import Extension.Bidisk
open Complex Metric Filter Topology
noncomputable section
namespace Signed
abbrev Map3 := ℂ → ℂ → ℂ → ℂ
structure DiskMap (F : Map3) : Prop where
  diff : ∀ z g : ℂ, ‖z‖ ≤ 1/5 → ‖g‖ ≤ 7/200 →
    DifferentiableOn ℂ (F z g) (closedBall 0 0.26)
  edge : ∀ z g : ℂ, ‖z‖ ≤ 1/5 → ‖g‖ ≤ 7/200 →
    ∀ x : ℂ, ‖x‖ = 0.26 → ‖F z g x‖ ≤ 0.96*0.26
def RealLink (e : ℕ) (F : Map3) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ p : ℝ, 0.49 ≤ p → p < 1/2 →
    balance e m p = 0 → let x := Real.sqrt (m:ℝ)*bias p
    |x| < 0.26 → F (t m) (corr m) x = x
open scoped Classical in
def rootY (F : Map3) (z g : ℂ) : ℂ :=
  if h : ∃ a : ℂ, ‖a‖ < 0.26 ∧ F z g a = a then Classical.choose h else 0
lemma rootSpec {F : Map3} (d : DiskMap F) {z g : ℂ} (hz : ‖z‖ ≤ 1/5) (hg : ‖g‖ ≤ 7/200) :
    ‖rootY F z g‖ < 0.26 ∧ F z g (rootY F z g) = rootY F z g ∧
    ‖deriv (F z g) (rootY F z g)‖ < 1 ∧
    ∀ b : ℂ, ‖b‖ ≤ 0.26 → F z g b = b → b = rootY F z g := by
  obtain ⟨a,l,e,r,u⟩ := simpleFixed (by norm_num) (d.diff z g hz hg) (d.edge z g hz hg)
  have p : ∃ x : ℂ, ‖x‖ < 0.26 ∧ F z g x = x := ⟨a,l,e⟩
  have s := Classical.choose_spec p
  rw [rootY,dif_pos p,u _ s.1.le s.2]
  exact ⟨l,e,r,u⟩
theorem rootSeries {e : ℕ} {F : Map3} (he : e ≤ 1) (d : DiskMap F) (r : RealLink e F)
    (s : Slices (rootY F)) :
    Small (coeffs (rootY F)) ∧ ∃ M, Expansion e M (coeffs (rootY F)) := by
  have b := cauchyBound (Y:=rootY F) (fun _ _ h k => (rootSpec d h k).1.le)
  refine ⟨b,?_⟩
  apply Eventually.exists_forall_of_atTop
  filter_upwards [enters he,r,eventually_ge_atTop 26] with m h k hm
  obtain ⟨a,l,q,u,v⟩ := h
  obtain ⟨j,i,n,o⟩ := range (m:=(m:ℝ)) (by exact_mod_cast (by omega : 25 < m))
  have w := rootSpec d (z:=t m) (g:=corr m)
    (by rw [norm_real,Real.norm_eq_abs,abs_of_pos j];exact i.le)
    (by rw [norm_real,Real.norm_eq_abs,abs_of_nonneg n];exact o.le)
  have t1 := w.2.2.2 (y e m) (by rw [norm_real,Real.norm_eq_abs];exact u.le) (k _ a l q u)
  have t2 := jointSum s b j.le i n o
  rw [←t1,ofReal_re,v] at t2
  exact t2
#print axioms rootSeries
end Signed
