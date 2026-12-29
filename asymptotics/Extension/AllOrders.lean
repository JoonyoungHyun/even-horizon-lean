import Extension.Truncation
import Extension.Watson
open Filter Topology Real
noncomputable section
namespace Signed
lemma t_lim : Tendsto (fun m : ℕ => t m) atTop (𝓝 0) := by
  have q := (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop.sqrt
  rw [sqrt_zero] at q
  apply q.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [Pi.inv_apply,t,rpow_neg (Nat.cast_nonneg _),←sqrt_eq_rpow,sqrt_inv]
def smallG (a : ℕ → ℝ) (n : ℕ) (x : ℝ) := x^2 * poly a n (x^2)
lemma smallGA (a : ℕ → ℝ) (n : ℕ) : AnalyticAt ℝ (smallG a n) 0 := by
  have i : AnalyticAt ℝ (fun x : ℝ => x) 0 := analyticAt_id
  unfold smallG poly
  apply (i.pow 2).mul
  exact Finset.analyticAt_sum _ (fun j _ => ((i.pow 2).pow j).mul analyticAt_const)
lemma cutA (a : ℕ → ℝ) (n : ℕ) (c : IJ → ℝ) :
    AnalyticAt ℝ (fun x => cut n c x (smallG a n x)) 0 := by
  have i : AnalyticAt ℝ (fun x : ℝ => x) 0 := analyticAt_id
  unfold cut term
  exact Finset.analyticAt_sum _ (fun k _ => analyticAt_const.mul
    ((i.pow _).mul ((smallGA a n).pow _)))
lemma taylorAlong {F : ℝ → ℝ} (h : AnalyticAt ℝ F 0) (n : ℕ) :
    ∃ (a : ℕ → ℝ) (B : ℝ), ∀ᶠ m : ℕ in atTop,
      |F (t m) - poly a (n+1) (t m)| ≤ B*(t m)^(n+1) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨B,b⟩ := Asymptotics.isBigO_iff.mp (hp.isBigO_sub_partialSum_pow (n+1))
  refine ⟨p.coeff,B,?_⟩
  filter_upwards [t_lim.eventually b,eventually_gt_atTop 25] with m z hm
  have pos := (range (by exact_mod_cast hm : (25:ℝ)<m)).1
  simp only [FormalMultilinearSeries.partialSum,FormalMultilinearSeries.apply_eq_pow_smul_coeff,
    smul_eq_mul,zero_add,Real.norm_eq_abs,abs_of_pos pos,abs_of_pos (pow_pos pos (n+1))] at z
  exact z
theorem anyOrder {ε M : ℕ} {c : IJ → ℝ} (hc : Small c) (e : Expansion ε M c) (n : ℕ) :
    ∃ (a : ℕ → ℝ) (B : ℝ), ∀ᶠ m : ℕ in atTop,
      |2*Failure.deficit ε m - poly a (n+1) (t m)| ≤ B*(t m)^(n+1) := by
  obtain ⟨a,w⟩ := watson
  obtain ⟨B,hB⟩ := w n
  obtain ⟨p,D,r⟩ := taylorAlong (cutA a n c) n
  have s := ((smallGA a n).continuousAt.tendsto.comp t_lim).abs
  rw [show smallG a n 0 = 0 by simp [smallG],abs_zero] at s
  refine ⟨p,10^(n+1)*major c + lip n c * |B| + D,?_⟩
  filter_upwards [r,s.eventually (gt_mem_nhds zero_lt_one),
    t_lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/10)),
    eventually_ge_atTop (max M 26)] with m k y l hm
  have mp : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have tp := (range (by exact_mod_cast (by omega : 25 < m) : (25:ℝ)<m)).1
  have q := (corrLap mp).2
  have v : corr m ≤ t m^2 := by
    rw [tsq mp,←one_div];exact q.2.trans (one_div_le_one_div_of_le mp (by linarith))
  have z := truncate n tp.le l.le q.1 v hc (e m (by omega))
  rw [mul_pow] at z
  have h : |corr m - smallG a n (t m)| ≤ |B| *(t m)^(n+1) := by
    rw [smallG,tsq mp]
    apply le_trans (hB m mp)
    rw [←tsq mp]
    exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by positivity)
      (by nlinarith : t m ^ 2 ≤ t m) _) (by positivity) (abs_nonneg _)
  have l1 : 0 ≤ lip n c := Finset.sum_nonneg (fun _ _ => by positivity)
  have j := (cut_lip n c (by rw [abs_of_nonneg q.1];nlinarith : |corr m| ≤ 1)
    (show |smallG a n (t m)| ≤ 1 from y.le) (by rw [abs_of_pos tp];linarith : |t m| ≤ 1)).trans
    (mul_le_mul_of_nonneg_left h l1)
  rw [abs_le] at z j k ⊢
  constructor <;> linarith only [z,j,k]
#print axioms anyOrder
end Signed
