import Extension.Equations
open Filter Topology EvenProof
noncomputable section
namespace Signed
def prob (e m : ℕ) := cutoff (2*m+e)
lemma p_bounds {e m : ℕ} (he : e ≤ 1) (hm : 50 ≤ m) : 0.49 ≤ prob e m ∧ prob e m < 1/2 := by
  refine ⟨?_,(root (by omega : 4 ≤ 2*m+e)).2.1⟩
  interval_cases e
  · exact (ph hm).1
  · exact (ph hm).1.trans (oddExact hm).1.le
lemma p_lim {e : ℕ} (he : e ≤ 1) : Tendsto (prob e) atTop (𝓝 (1/2)) := by
  interval_cases e
  · exact fair
  · exact oddFair
def shortB (m : ℕ) := B (pay (pe m)) (pe m) m
lemma short_bound : ∀ᶠ m in atTop, |shortB m / C (pe m) m| ≤ 2 := by
  have b := ((increments fair 0).2).sub ((increments fair 5).2)
  have a := ((increments fair 0).2).sub ((increments fair 4).2)
  norm_num at a b
  filter_upwards [threeReturns,eventually_ge_atTop 50,
    b.eventually (gt_mem_nhds (by norm_num : (5:ℝ)/4 < 2)),
    a.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))] with m h hm u l
  have cp := cpos (ph hm).1 (ph hm).2 m
  have g4 := div_pos h.1 cp
  have g5 := div_neg_of_neg_of_pos h.2.1 cp
  change |gain m 0 / C (pe m) m| ≤ 2
  rw [abs_le]
  simp only [sub_div] at u l
  constructor <;> linarith
lemma mass_pos {p : ℝ} (lo : 0.49 ≤ p) (hi : p < 1/2) (m : ℕ) : 0 < mass p m :=
  mul_pos (by positivity) (cpos lo (by linarith) m)
lemma b_lim {e : ℕ} (he : e ≤ 1) :
    Tendsto (fun m => B (pay (prob e m)) (prob e m) m / mass (prob e m) m) atTop (𝓝 0) := by
  interval_cases e
  · change Tendsto (fun m => shortB m / mass (pe m) m) _ _
    have z : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) :=
      (tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) (g:=fun n : ℕ => (n:ℝ)+1)
        (fun n => by dsimp;linarith) tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have w := z.const_mul 2
    rw [mul_zero] at w
    have w' := w.neg
    rw [neg_zero] at w'
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' w' w
    all_goals
      filter_upwards [short_bound,eventually_ge_atTop 50] with m b hm
      have a := mul_le_mul_of_nonneg_right b (show (0:ℝ) ≤ ((m:ℝ)+1)⁻¹ by positivity)
      rw [show |shortB m / C (pe m) m| * ((m:ℝ)+1)⁻¹ = |shortB m / mass (pe m) m| by rw [mass,abs_div,abs_div,abs_mul,abs_of_pos (by positivity : 0 < (m:ℝ)+1),div_eq_mul_inv,div_eq_mul_inv,mul_inv_rev,mul_assoc]] at a
      have h := abs_le.mp a
      first | exact h.1 | exact h.2
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 50] with m hm
    rw [prob,(oddExact hm).2,zero_div]
#print axioms b_lim
def regular (p v : ℝ) := (da p-db p)/2 - bias p*v/(2*(1-p)*(2-v)) +
  6*(1-p)*v/(1+2*v) - (4*p^3-11*p^2+11*p-3)*v/(p*(1-p)*(1+v))
lemma regular_eq (p m : ℝ) (h : 0 < m) : regular p m⁻¹ = oddR p m := by
  unfold regular oddR
  have a : 2-m⁻¹ = (2*m-1)/m := by field_simp
  have b : 1+2*m⁻¹ = (m+2)/m := by field_simp
  have c : 1+m⁻¹ = (m+1)/m := by field_simp
  rw [a,b,c,mul_div_assoc',mul_div_assoc']
  simp only [div_div_eq_mul_div,div_mul_eq_mul_div,←div_eq_mul_inv]
  field_simp
def R (p : ℝ) (m : ℕ) := common p (maj p m) / mass p m
lemma R_lim {e : ℕ} (he : e ≤ 1) :
    Tendsto (fun m => R (prob e m) m) atTop (𝓝 (1/2)) := by
  have c : ContinuousAt (fun u : ℝ × ℝ => regular u.1 u.2) (1/2,0) := by
    unfold regular da db bias;fun_prop (disch:=norm_num)
  have d := c.tendsto.comp ((p_lim he).prodMk_nhds (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop)
  have v := (b_lim he).sub d
  simp only [Function.comp_def,show 0-regular (1/2) 0=1/2 by norm_num [regular,da,db,bias]] at v
  apply v.congr'
  filter_upwards [eventually_ge_atTop 50] with m hm
  obtain ⟨lo,hi⟩ := p_bounds he hm
  simp only [Pi.inv_apply]
  rw [regular_eq _ (m:ℝ) (by exact_mod_cast (by omega : 0 < m)),(gains lo (by linarith) m (by omega)).2,
    add_div,mul_div_cancel_left₀ _ (mass_pos lo hi m).ne',add_sub_cancel_right]
  rfl
#print axioms R_lim
end Signed
