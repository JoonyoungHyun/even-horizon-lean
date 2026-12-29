import Extension.Second
open Real Filter Topology
noncomputable section
namespace Signed
lemma convertD {x : ℝ} (p : 0 < x) (h : equation x = 0) :
    104*x^2/(5-probLimit x) = 416*(x/√2)^3/phi (2*(x/√2)) := by
  have r : x*(5-probLimit x)=1/2*u*exp (-x^2) := sub_eq_zero.mp h
  have b : 0 < 5-probLimit x := pos_of_mul_pos_right (r.symm ▸ (by have := upos; positivity) : 0 < x*(5-probLimit x)) p.le
  have := upos
  rw [phi_eq,div_pow,pow_succ (√2) 2,sq_sqrt (by norm_num)]
  field_simp
  linear_combination -416*x^2*√2*r
def residual (C : ℝ) (n : ℕ) := (n:ℝ)*(1/2-EvenProof.cutoff n)-√(n:ℝ)*C
lemma horizonD {x : ℝ} {e : ℕ} (he : e ≤ 1) (p : 0 < x) (h : equation x = 0)
    (hx : Tendsto (y e) atTop (𝓝 x)) :
    Tendsto (fun m => residual (x/√2) (2*m+e)) atTop (𝓝 (416*(x/√2)^3/phi (2*(x/√2)))) := by
  have z := second he hx h
  rw [convertD p h] at z
  have l : Tendsto (fun m : ℕ => √(m:ℝ)) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (a^2))] with m hm
    exact le_sqrt_of_sq_le hm
  have q : Tendsto (fun m : ℕ => √(2*(m:ℝ)+e)+√(2*m)) atTop atTop := by
    apply tendsto_atTop_mono _ l
    intro m
    exact le_add_of_nonneg_of_le (sqrt_nonneg _) (sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α:=ℝ) m]))
  have v := (z.add (((p_lim he).const_sub (1/2)).const_mul (e:ℝ))).sub
    (((tendsto_const_nhds (x:=(e:ℝ))).div_atTop q).mul_const (x/√2))
  rw [sub_self,mul_zero,add_zero,zero_mul,sub_zero] at v
  apply v.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  have a : (e:ℝ)/(√(2*(m:ℝ)+e)+√(2*m)) = √(2*(m:ℝ)+e)-√(2*m) := by
    rw [div_eq_iff (by positivity)]
    nlinarith [sq_sqrt (by positivity : (0:ℝ) ≤ 2*m+e),sq_sqrt (by positivity : (0:ℝ) ≤ 2*m)]
  rw [a,sqrt_mul (by norm_num : (0:ℝ) ≤ 2),residual]
  unfold y bias prob
  push_cast
  field_simp
  linear_combination 2*(1-2*EvenProof.cutoff (2*m+e))*√2*sq_sqrt mp.le
theorem cutoffSecond :
    ∃ C : ℝ, 0 < C ∧ phi (2*C) = C*(10-2*Phi (2*C)) ∧
    Tendsto (residual C) atTop (𝓝 (416*C^3/phi (2*C))) := by
  obtain ⟨x,hx,h,v⟩ := scaledLimit
  refine ⟨x/√2,div_pos hx.1 (by positivity),?_,?_⟩
  · rw [phi_eq,Phi_eq]
    unfold equation at h
    field_simp
    linarith
  · have t : Tendsto (fun n : ℕ => n/2) atTop atTop := by
      apply tendsto_atTop.2
      intro k
      filter_upwards [eventually_ge_atTop (2*k)] with n hn
      omega
    have u (e : ℕ) (he : e ≤ 1) := (horizonD he hx.1 h (v e he)).comp t
    apply tendsto_def.mpr
    intro S hs
    filter_upwards [tendsto_def.mp (u 0 (by decide)) S hs,tendsto_def.mp (u 1 le_rfl) S hs] with n a b
    simp only [Set.mem_preimage,Function.comp_apply] at a b ⊢
    rcases (show 2*(n/2)+0=n ∨ 2*(n/2)+1=n by omega) with l|l
    · rw [l] at a;exact a
    · rw [l] at b;exact b
#print axioms cutoffSecond
end Signed
