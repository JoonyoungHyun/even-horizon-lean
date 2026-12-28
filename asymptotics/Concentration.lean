import GrowthLaw
open MeasureTheory Filter Topology Real
noncomputable section
namespace Failure
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
def phase (x w r : ℝ) := log x + r * log w
lemma power_bounds {x w r : ℝ} (hx : 0 < x) (hw : 0 < w) (hw' : w ≤ 1)
    {m N : ℕ} (hm : N ≤ m) (hn : 1 ≤ r*N) :
    exp (phase x w r)^m ≤ x^m * w^(ray r m) ∧
    x^m * w^(ray r m) ≤ x^N * exp (phase x w r)^(m-N) := by
  have h : 0 ≤ r*m := by
    have : 0 ≤ r := le_of_not_gt fun h => by
      have := mul_nonpos_of_nonpos_of_nonneg h.le (Nat.cast_nonneg (α:=ℝ) N)
      linarith
    positivity
  have h₁ := mul_le_mul_of_nonpos_right (Nat.floor_le h) (log_nonpos hw.le hw')
  have h₂ := mul_le_mul_of_nonpos_right (show r*m-r*N ≤ (ray r m : ℝ) by
    unfold ray; linarith [Nat.lt_floor_add_one (r*m)]) (log_nonpos hw.le hw')
  unfold ray at h₂ ⊢
  unfold phase
  constructor
  · rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
        log_pow,log_exp,log_pow,log_pow]
    linarith
  · rw [←log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_pow,log_exp,Nat.cast_sub hm]
    linarith

theorem band_gap {X W F L : α → ℝ} {r a b : ℝ} {N : ℕ}
    (hx : ∀ s, 0 < X s) (hw : ∀ s, 0 < W s) (hw' : ∀ s, W s ≤ 1)
    (hn : 1 ≤ r*N) (hab : b < a)
    (hl : Integrable L μ) (hp : 0 < ∫ s, L s ∂μ)
    (hf : Integrable (fun s => X s^N * F s) μ)
    (band : ∀ s, 0 < L s → L s ≤ F s ∧ a ≤ phase (X s) (W s) r)
    (bad : ∀ s, F s < 0 → phase (X s) (W s) r ≤ b) :
    Gap μ (fun m => ker X W F m (ray r m)) := by
  refine ⟨exp a,exp b/exp a,L,fun s => |X s^N * F s| / exp b ^ N,
    exp_pos _,by positivity,(div_lt_one (exp_pos _)).mpr (exp_lt_exp.mpr hab),
    hl,hf.abs.div_const _,hp,?_⟩
  filter_upwards [eventually_ge_atTop N] with m hm s
  have xx := hx s
  have ww := hw s
  obtain ⟨lo,hi⟩ := power_bounds xx ww (hw' s) hm hn
  change exp a ^ m * (L s - (exp b / exp a)^m * (|X s^N * F s| / exp b^N)) ≤
    X s^m * F s * W s^(ray r m)
  rw [mul_sub,←mul_assoc,div_pow,mul_div_cancel₀ _ (by positivity : exp a ^ m ≠ 0),
      ←mul_div_assoc, mul_div_right_comm,div_eq_mul_inv,←pow_sub₀ _ (exp_pos b).ne' hm,
      mul_right_comm (X s^m)]
  by_cases hs : 0 < L s
  · obtain ⟨e,p⟩ := band s hs
    apply le_trans (sub_le_self _ (by positivity))
    exact mul_le_mul ((pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr p) _).trans lo) e hs.le (by positivity)
  have hls := mul_nonpos_of_nonneg_of_nonpos (pow_pos (exp_pos a) m).le (le_of_not_gt hs)
  by_cases neg : F s < 0
  · have t := hi.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr (bad s neg)) _) (by positivity))
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) neg.le)]
    linarith [mul_le_mul_of_nonpos_right t neg.le]
  · exact le_trans (le_trans (sub_le_self _ (by positivity)) hls)
      (mul_nonneg (by positivity) (le_of_not_gt neg))
#print axioms band_gap
lemma tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x - log y ≤ (x-y)/y := by
  rw [←log_div hx.ne' hy.ne',sub_div,div_self hy.ne']
  exact log_le_sub_one_of_pos (div_pos hx hy)

theorem away {x y r : ℝ} {d : ℕ} (hd : 0 < d)
    (hx : 0 < x) (hy : 0 < y) (h1 : x^d < 1) (h2 : y^d < 1)
    (hr : 0 ≤ r) (side : (x^d-y^d)*(1-y^d-r*d*y^d) ≤ 0) :
    phase x (1-x^d) r ≤ phase y (1-y^d) r := by
  have dn : (0:ℝ) < d := by exact_mod_cast hd
  have yy := pow_pos hy d
  have ww := sub_pos.mpr h2
  have t := tangent (pow_pos hx d) yy
  rw [log_pow,log_pow] at t
  have u := mul_le_mul_of_nonneg_left (tangent (sub_pos.mpr h1) ww) hr
  have e : (x^d-y^d)/y^d + d*(r*((1-x^d-(1-y^d))/(1-y^d))) ≤ 0 := by
    field_simp
    apply div_nonpos_of_nonpos_of_nonneg _ (mul_pos yy ww).le
    linarith
  unfold phase
  apply le_of_mul_le_mul_left _ dn
  linarith [mul_le_mul_of_nonneg_left u dn.le]
#print axioms away

def LocalSign (μ : Measure α) (X F : α → ℝ) (d : ℕ) (r : ℝ) :=
  ∃ (L : α → ℝ) (a b : ℝ), b < a ∧ Integrable L μ ∧ 0 < (∫ s, L s ∂μ) ∧
    (∀ s, 0 < L s → L s ≤ F s ∧ a ≤ phase (X s) (1-X s^d) r) ∧
    ∀ s, F s < 0 → ∃ y : ℝ, 0 < y ∧ y^d < 1 ∧
      (X s^d-y^d)*(1-y^d-r*d*y^d) ≤ 0 ∧ phase y (1-y^d) r ≤ b

theorem local_gap {X F : α → ℝ} {d M : ℕ} {r : ℝ}
    (hd : 0 < d) (hx : ∀ s, 0 < X s) (hw : ∀ s, X s^d < 1)
    (hr : 0 < r) (hf : ∀ m ≥ M, Integrable (fun s => X s^m * F s) μ)
    (hs : LocalSign μ X F d r) :
    Gap μ (fun m => ker X (fun s => 1-X s^d) F m (ray r m)) := by
  obtain ⟨L,a,b,h,hl,hp,hb,hu⟩ := hs
  obtain ⟨n,hn⟩ := exists_nat_gt (1/r)
  have ht : 1 ≤ r * ↑(max n M) := by
    rw [mul_comm,←div_le_iff₀ hr]
    exact hn.le.trans (Nat.cast_le.mpr (le_max_left _ _))
  refine band_gap hx (fun s => sub_pos.mpr (hw s))
    (fun s => sub_le_self _ (pow_pos (hx s) d).le) ht h hl hp (hf _ (le_max_right _ _)) hb ?_
  intro s neg
  obtain ⟨y,hy,hy',side,bd⟩ := hu s neg
  exact (away hd (hx s) hy (hw s) hy' hr.le side).trans bd
#print axioms local_gap
end Failure
