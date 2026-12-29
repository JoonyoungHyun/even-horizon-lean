import Extension.Gap
open Filter Topology Real MeasureTheory EvenProof
noncomputable section
namespace Signed
variable {x : ℝ}
lemma meanGap (v : ∀ e : ℕ, e ≤ 1 → Tendsto (y e) atTop (𝓝 x))
    {F : ℕ → ℕ → ℝ} {a b : ℝ} (l : ∀ e : ℕ, e ≤ 1 → Tendsto (F e) atTop (𝓝 a))
    (f g : ℕ → ℝ → ℝ) (eq : ∀ e m, 50 ≤ m → F e m = f m (y e m))
    (df : ∀ m, 50 ≤ m → ∀ z, HasDerivAt (f m) (g m z) z)
    (conv : ∀ z : ℕ → ℝ, Tendsto z atTop (𝓝 x) → Tendsto (fun m => g m (z m)) atTop (𝓝 b)) :
    Gap F a b := by
  have ex (m : ℕ) : ∃ z, 50 ≤ m → y 1 m ≤ z ∧ z ≤ y 0 m ∧ F 0 m-F 1 m=g m z*(y 0 m-y 1 m) := by
    by_cases h : 50 ≤ m
    · have p : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
      have r : y 1 m < y 0 m := by
        apply mul_lt_mul_of_pos_left _ (sqrt_pos.mpr p)
        unfold bias prob
        simp only [Nat.add_zero]
        have i := (oddExact h).1
        unfold pe at i
        linarith
      obtain ⟨z,hz,s⟩ := exists_hasDerivAt_eq_slope (f m) (g m) r
        (continuous_iff_continuousAt.mpr (fun t => (df m h t).continuousAt)).continuousOn
        (fun t _ => df m h t)
      refine ⟨z,fun _ => ⟨hz.1.le,hz.2.le,?_⟩⟩
      rw [eq 0 m h,eq 1 m h]
      exact ((eq_div_iff (sub_ne_zero.mpr r.ne')).mp s).symm
    · exact ⟨0,fun q => (h q).elim⟩
  choose z hz using ex
  have t : Tendsto z atTop (𝓝 x) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (v 1 le_rfl) (v 0 (by decide))
    · filter_upwards [eventually_ge_atTop 50] with m h;exact (hz m h).1
    · filter_upwards [eventually_ge_atTop 50] with m h;exact (hz m h).2.1
  refine ⟨l,_,conv z t,?_⟩
  filter_upwards [eventually_ge_atTop 50] with m h
  exact (hz m h).2.2
def kernel (m : ℕ) (z : ℝ) := (1-z^2/(m:ℝ))^(m-1)
lemma kernelLim {z : ℕ → ℝ} (h : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun m => kernel m (z m)) atTop (𝓝 (exp (-x^2))) := by
  have a := ((h.pow 2).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))).const_sub 1
  rw [sub_zero] at a
  have b := (normalLimit tendsto_id (h.pow 2)).div a one_ne_zero
  rw [div_one] at b
  apply b.congr'
  filter_upwards [a.eventually (isOpen_ne.mem_nhds one_ne_zero),eventually_gt_atTop 0] with m l p
  simp only [id_eq,kernel,Pi.div_apply]
  rw [div_eq_iff l,←pow_succ,Nat.sub_add_cancel p]
#print axioms meanGap
end Signed
