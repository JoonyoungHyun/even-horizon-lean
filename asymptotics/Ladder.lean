import Failure
import EvenProof.Walk
open MeasureTheory Filter Topology
noncomputable section
namespace Failure
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
def Gap (μ : Measure α) (u : ℕ → α → ℝ) : Prop :=
  ∃ (A r : ℝ) (L C : α → ℝ), 0 < A ∧ 0 ≤ r ∧ r < 1 ∧
    Integrable L μ ∧ Integrable C μ ∧ 0 < (∫ s, L s ∂μ) ∧
    ∀ᶠ m in atTop, ∀ s, A^m * (L s - r^m * C s) ≤ u m s

theorem gap_pos {u : ℕ → α → ℝ} (g : Gap μ u)
    (hu : ∀ᶠ m in atTop, Integrable (u m) μ) :
    ∀ᶠ m in atTop, 0 < ∫ s, u m s ∂μ := by
  obtain ⟨A,r,L,C,ha,hr,hr',hl,hc,hp,h⟩ := g
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').mul_const (∫ s, C s ∂μ)
  rw [zero_mul] at t
  filter_upwards [t.eventually (gt_mem_nhds hp),h,hu] with m hm hs hi
  have e := integral_mono ((hl.sub (hc.const_mul (r^m))).const_mul (A^m)) hi hs
  simp only [Pi.sub_apply] at e
  rw [integral_const_mul,integral_sub hl (hc.const_mul _),integral_const_mul] at e
  exact lt_of_lt_of_le (mul_pos (pow_pos ha _) (sub_pos.mpr hm)) e

def ker (X W f : α → ℝ) (m k : ℕ) (s : α) := X s ^ m * f s * W s ^ k
theorem propagate {X W f E : α → ℝ} {c : ℝ}
    (hx : ∀ s, 0 ≤ X s) (hw : ∀ s, 0 ≤ W s) (hc : 0 < c)
    (he : ∀ s, E s ≤ f s)
    (left : ∀ s, W s ≤ c → 0 ≤ E s) (right : ∀ s, c ≤ W s → E s ≤ 0)
    {m k j : ℕ} (hj : j ≤ k)
    (hi : Integrable (ker X W f m j) μ) (hi' : Integrable (ker X W E m k) μ)
    (hp : 0 < ∫ s, ker X W E m k s ∂μ) :
    0 < ∫ s, ker X W f m j s ∂μ := by
  apply earlier (inv_pos.mpr (pow_pos hc (k-j))) hi hi' _ hp
  intro s
  rw [inv_mul_le_iff₀ (pow_pos hc _)]
  unfold ker
  have a := hx s
  have b := hw s
  have hh : E s * W s^(k-j) ≤ f s * c^(k-j) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (he s) (pow_pos hc (k-j)).le)
    rcases le_total (W s) c with h|h
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b h _) (left s h)
    · exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hc.le h _) (right s h)
  calc
    _ = X s^m * W s^j * (E s * W s^(k-j)) := by
      rw [← mul_assoc, mul_right_comm (X s^m) (W s^j), mul_assoc (X s^m * E s), ←pow_add,Nat.add_sub_of_le hj]
    _ ≤ X s^m * W s^j * (f s * c^(k-j)) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

def K (d : ℕ) (a : ℕ → ℝ) (m : ℕ) : ℕ := by
  classical
  exact if h : ∃ k, signed d a k m < 0 then Nat.find h else 0

theorem rangeK {d m l u : ℕ} {a : ℕ → ℝ}
    (hl : ∀ j ≤ l, 0 ≤ signed d a j m) (hu : signed d a u m < 0) :
    l < K d a m ∧ K d a m ≤ u := by
  classical
  have h : ∃ k, signed d a k m < 0 := ⟨u,hu⟩
  rw [K,dif_pos h]
  exact ⟨lt_of_not_ge (fun e => not_le_of_gt (Nat.find_spec h) (hl _ e)),Nat.find_min' h hu⟩
#print axioms gap_pos
#print axioms propagate
#print axioms rangeK

theorem rounding {d m : ℕ} {a : ℕ → ℝ} {u : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hu : ∀ j : ℕ, u j = signed d a j m)
    (h : ∀ y : ℝ, 0 ≤ y → y ≤ x → 0 ≤ u y)
    (r : ∀ y : ℝ, x < y → y ≤ x+1 → u y < 0) :
    K d a m = ⌊x⌋₊+1 := by
  obtain ⟨a1,a2⟩ := first hx h r
  rw [hu] at a1
  have z := rangeK (l:=⌊x⌋₊) (fun j hj => by rw [←hu]; exact a2 j (by omega)) a1
  omega
#print axioms rounding
end Failure
