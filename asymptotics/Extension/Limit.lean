import Extension.Crossing
import Extension.Identity
open MeasureTheory Real Set Filter Topology Failure
noncomputable section
namespace Signed
theorem limit {ε d M : ℕ} {c : IJ → ℝ} {z u : ℝ} (hd : 0 < d)
    (hc : Small c) (series : Expansion ε M c)
    (sign : Crossing (fun s => rho c s / 2) z u) :
    Tendsto (fun m : ℕ => (Failure.K d (deficit ε) m : ℝ) / m) atTop
      (𝓝 ((exp (d*z)-1)/d)) := by
  let f := fun s => rho c s / 2
  have ha (m : ℕ) (hm : max 26 M ≤ m) : deficit ε m = ∫ s, X s^m*f s := by
    rw [stoppingLap hc series hm]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : 0 < x
    · simp [X,f,h]
    · simp [f,support c (le_of_not_gt h)]
  have hi (m : ℕ) (hm : max 26 M ≤ m) : Integrable (fun s => X s^m*f s) := by
    by_contra n
    have pos : 0 < deficit ε m :=
      sub_pos.mpr (EvenProof.root (by omega : 4 ≤ 2*m+ε)).2.1
    rw [ha m hm,integral_undef n] at pos
    exact lt_irrefl _ pos
  apply cutoff_growth ha (fun m hm k => weighted hd k (hi m hm))
    (fun m hm k => weighted hd k (envInt z (hi m hm))) xp (xpow hd)
    (sub_pos.mpr (xpow hd z)) _ _ _ (slope_pos hd sign.pos) hd (below hd sign) (above hd sign)
  · intro x
    unfold env
    split
    · exact le_rfl
    · exact neg_abs_le _
  · intro x h
    by_cases hx : 0 < x
    · have l : x ≤ z := le_of_not_gt (fun t => by linarith [antix hd sign.pos t])
      rw [env,if_pos l]
      rcases l.eq_or_lt with rfl|lt
      · exact sign.root.ge
      · exact (sign.first x ⟨hx,lt⟩).le
    · rw [env,if_pos ((le_of_not_gt hx).trans sign.pos.le)]
      exact (sign.zero x (le_of_not_gt hx)).ge
  · intro x h
    rw [env]
    split
    next l =>
      rcases l.eq_or_lt with rfl|lt
      · exact sign.root.le
      · by_cases hx : 0 < x
        · linarith [antix hd hx lt]
        · exact (sign.zero x (le_of_not_gt hx)).le
    next => exact neg_nonpos.mpr (abs_nonneg _)
#print axioms limit
end Signed
