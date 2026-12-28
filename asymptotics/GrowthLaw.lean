import Ladder
open MeasureTheory Filter Topology
noncomputable section
namespace Failure
def deficit (ε m : ℕ) : ℝ := 1/2 - EvenProof.cutoff (2*m+ε)
def ray (r : ℝ) (m : ℕ) := ⌊r*m⌋₊
theorem growth {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ε d M : ℕ} {X f E : α → ℝ} {c R : ℝ}
    (ha : ∀ m ≥ M, deficit ε m = ∫ s, X s ^ m * f s ∂μ)
    (hi : ∀ m ≥ M, ∀ k, Integrable (ker X (fun s => 1-X s^d) f m k) μ)
    (hi' : ∀ m ≥ M, ∀ k, Integrable (ker X (fun s => 1-X s^d) E m k) μ)
    (hx : ∀ s, 0 ≤ X s) (hw : ∀ s, 0 ≤ 1-X s^d) (hc : 0 < c)
    (he : ∀ s, E s ≤ f s) (left : ∀ s, 1-X s^d ≤ c → 0 ≤ E s)
    (right : ∀ s, c ≤ 1-X s^d → E s ≤ 0)
    (hr : 0 < R)
    (below : ∀ a < R, ∃ r, a < r ∧ r < R ∧
      Gap μ (fun m => ker X (fun s => 1-X s^d) E m (ray r m)))
    (above : ∀ b > R, ∃ t, R < t ∧ t < b ∧
      Gap μ (fun m s => -ker X (fun s => 1-X s^d) f m (ray t m) s)) :
    Tendsto (fun m : ℕ => (K d (deficit ε) m : ℝ) / m) atTop (𝓝 R) := by
  have squeeze (a b : ℝ) (ha' : a < R) (hb : R < b) :
      ∀ᶠ m : ℕ in atTop, a < (K d (deficit ε) m : ℝ) / m ∧ (K d (deficit ε) m : ℝ) / m < b := by
    obtain ⟨r,ar,_,g⟩ := below a ha'
    obtain ⟨t,rt,tb,g'⟩ := above b hb
    have pos := gap_pos g (by
      filter_upwards [eventually_ge_atTop M] with m hm
      exact hi' m hm _)
    have neg := gap_pos g' (by
      filter_upwards [eventually_ge_atTop M] with m hm
      exact (hi m hm _).neg)
    filter_upwards [pos,neg,eventually_ge_atTop M,eventually_gt_atTop (0:ℕ)] with m hp hn hm hm0
    rw [integral_neg,neg_pos] at hn
    have tr (k : ℕ) := transform ha d hi k m hm
    have up : signed d (deficit ε) (ray t m) m < 0 := by rw [tr]; exact hn
    have low (j : ℕ) (hj : j ≤ ray r m) : 0 ≤ signed d (deficit ε) j m := by
      rw [tr]
      exact (propagate hx hw hc he left right hj (hi m hm j) (hi' m hm _) hp).le
    obtain ⟨h1,h2⟩ := rangeK low up
    have hm' : (0:ℝ) < m := by exact_mod_cast hm0
    constructor
    · apply (lt_div_iff₀ hm').mpr
      apply lt_trans (mul_lt_mul_of_pos_right ar hm')
      apply lt_of_lt_of_le (Nat.lt_floor_add_one _)
      exact_mod_cast Nat.succ_le_of_lt h1
    · apply (div_lt_iff₀ hm').mpr
      apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_right tb hm')
      exact le_trans (Nat.cast_le.mpr h2) (Nat.floor_le (mul_nonneg (hr.trans rt).le hm'.le))
  exact tendsto_order.mpr ⟨fun a h => (squeeze a (R+1) h (by linarith)).mono
    (fun _ h' => h'.1),fun b h => (squeeze 0 b hr h).mono (fun _ h' => h'.2)⟩
#print axioms growth
end Failure
