import Concentration
open MeasureTheory Filter Topology
noncomputable section
namespace Failure
theorem cutoff_growth {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ε d M : ℕ} {X f E : α → ℝ} {c R : ℝ}
    (ha : ∀ m ≥ M, deficit ε m = ∫ s, X s ^ m * f s ∂μ)
    (hi : ∀ m ≥ M, ∀ k, Integrable (ker X (fun s => 1-X s^d) f m k) μ)
    (hi' : ∀ m ≥ M, ∀ k, Integrable (ker X (fun s => 1-X s^d) E m k) μ)
    (hx : ∀ s, 0 < X s) (hw : ∀ s, X s^d < 1) (hc : 0 < c)
    (he : ∀ s, E s ≤ f s) (left : ∀ s, 1-X s^d ≤ c → 0 ≤ E s)
    (right : ∀ s, c ≤ 1-X s^d → E s ≤ 0)
    (hr : 0 < R)
    (hd : 0 < d)
    (below : ∀ a < R, ∃ r, a < r ∧ 0 < r ∧ r < R ∧ LocalSign μ X E d r)
    (above : ∀ b > R, ∃ t, R < t ∧ t < b ∧ LocalSign μ X (fun s => -f s) d t) :
    Tendsto (fun m : ℕ => (K d (deficit ε) m : ℝ) / m) atTop (𝓝 R) := by
  apply growth ha hi hi' (fun s => (hx s).le) (fun s => (sub_pos.mpr (hw s)).le) hc he left right hr
  · intro a h
    obtain ⟨r,u,p,v,g⟩ := below a h
    refine ⟨r,u,v,local_gap hd hx hw p (M:=M) ?_ g⟩
    intro m hm
    simpa [show @ker α = fun X W f m k s => X s ^ m * f s * W s ^ k from rfl] using hi' m hm 0
  · intro b h
    obtain ⟨t,u,v,g⟩ := above b h
    have hf : ∀ m ≥ M, Integrable (fun s => X s^m * -f s) μ := by
      intro m hm
      simp only [mul_neg]
      apply Integrable.neg
      simpa [show @ker α = fun X W f m k s => X s ^ m * f s * W s ^ k from rfl] using hi m hm 0
    refine ⟨t,u,v,?_⟩
    simpa [show @ker α = fun X W f m k s => X s ^ m * f s * W s ^ k from rfl] using local_gap hd hx hw (hr.trans u) hf g
#print axioms cutoff_growth
end Failure
