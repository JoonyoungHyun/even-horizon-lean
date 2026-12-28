import GrowthLaw
open Filter Topology
noncomputable section
namespace Failure
theorem window {B w : ℕ → ℕ → ℝ} {A D : ℕ → ℝ}
    (hd : ∀ᶠ m in atTop, 0 < D m)
    (hb : ∀ j : ℕ, 2 ≤ j → j ≤ 5 →
      Tendsto (fun m => (B j m - A m) / D m) atTop (𝓝 (1-(j:ℝ)/4)))
    (w2 : Tendsto (w 2) atTop (𝓝 (1/8)))
    (w3 : Tendsto (w 3) atTop (𝓝 (3/32)))
    (w4 : Tendsto (w 4) atTop (𝓝 (9/128)))
    (four : ∀ᶠ m in atTop, B 4 m ≤ 0 →
      B 4 m + w 2 m*(B 2 m-B 4 m) + w 3 m*(B 3 m-B 4 m) ≤ A m)
    (five : ∀ᶠ m in atTop, 0 ≤ B 5 m →
      A m ≤ B 5 m + w 2 m*(B 2 m-B 5 m) + w 3 m*(B 3 m-B 5 m) + w 4 m*(B 4 m-B 5 m)) :
    ∀ᶠ m in atTop, 0 < B 4 m ∧ B 5 m < 0 := by
  have b2 := hb 2 le_rfl (by decide)
  have b3 := hb 3 (by decide) (by decide)
  have b4 := hb 4 (by decide) (by decide)
  have b5 := hb 5 (by decide) le_rfl
  have t4 := (b4.add (w2.mul (b2.sub b4))).add (w3.mul (b3.sub b4))
  have t5 := ((b5.add (w2.mul (b2.sub b5))).add (w3.mul (b3.sub b5))).add (w4.mul (b4.sub b5))
  norm_num at t4 t5
  filter_upwards [hd,four,five,t4.eventually (lt_mem_nhds (by norm_num : (0:ℝ) < 11/128)),
    t5.eventually (gt_mem_nhds (by norm_num : -((47:ℝ)/512) < 0))] with m d p q u v
  field_simp at u v
  rw [div_lt_iff₀ d,zero_mul] at v
  constructor
  · exact lt_of_not_ge (fun h => by linarith [p h])
  · exact lt_of_not_ge (fun h => by linarith [q h])

theorem first_order {ε : ℕ} {scale H : ℕ → ℝ} {C : ℝ}
    (h : Tendsto H atTop (𝓝 0))
    (bound : ∀ᶠ m in atTop, 8 * |scale m * deficit ε m - C| ≤ |H m|) :
    Tendsto (fun m => scale m * deficit ε m) atTop (𝓝 C) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [bound,Metric.tendsto_nhds.mp h (8*δ) (by positivity)] with m b q
  simp only [Real.dist_eq,sub_zero] at q ⊢
  linarith

theorem parity {C f P D E O J Z : ℝ} (_c : 0 < C) (hf : 0 < f)
    (root : f = C*(10-2*P))
    (second : (10-2*P)*D - 8*C*(2*f+4*C*P) - 16*C*(2*f-4*C*(1-P)) = 0)
    (returns : J = (J+2*f)/8 + 3*(J+f)/32 + 9*J/128)
    (even : (10-2*P)*E+Z=J)
    (odd : (10-2*P)*O+Z+7*f/2=0) :
    D = 416*C^3/f ∧ J = 44*f/91 ∧ E-O = 725*C/182 := by
  have hj : J = 44*f/91 := by linarith
  refine ⟨(eq_div_iff hf.ne').mpr ?_,hj,?_⟩
  · rw [root] at second ⊢
    linear_combination C*second
  · apply mul_left_cancel₀ hf.ne'
    rw [root] at hj odd ⊢
    linear_combination C*even - C*odd + C*hj
#print axioms window
#print axioms first_order
#print axioms parity
end Failure
