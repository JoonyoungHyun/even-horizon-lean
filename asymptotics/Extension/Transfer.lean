import Extension.Majorants
import Extension.Integrated
import Extension.RealMap
open Metric Set Filter Topology Real Failure
noncomputable section
namespace Signed
structure Continuation (e : ℕ) (F : Map3) (G : ℂ → ℂ) : Prop where
  realMap : Scaled.Extends e F
  analytic : ∀ z g : ℂ, ‖z‖ ≤ 1/5 → ‖g‖ ≤ 7/200 →
    ∀ x : ℂ, ‖x‖ ≤ 0.26 → AnalyticAt ℂ (flatten F) ((z,g),x)
  edge : ∀ z g : ℂ, ‖z‖ ≤ 1/5 → ‖g‖ ≤ 7/200 →
    ∀ x : ℂ, ‖x‖ = 0.26 → Majorant.lead*‖F z g x‖ ≤
      0.26*(if e = 1 then Majorant.B+0.202 else Majorant.even)
  disk : DifferentiableOn ℂ G (closedBall 0 2)
  major : ∀ z : ℂ, ‖z‖ = 2 → ‖G z‖ ≤ Majorant.major
  trace : ∀ w ∈ Ioo (0:ℝ) (3/2), (G w).re = H (coeffs (rootY F)) w
theorem Continuation.inputs {e : ℕ} {F : Map3} {G : ℂ → ℂ} (d : Continuation e F G)
    (h : Fits (realCoeff G) (table e)) : Inputs e F G := by
  refine ⟨⟨d.analytic,?_⟩,Scaled.link d.realMap,
    ⟨d.disk,fun z hz => (d.major z hz).trans Majorant.majorBound.le,d.trace⟩,h⟩
  intro z g l k x hx
  have u := d.edge z g l k x hx
  obtain ⟨_,_,_,_,_,_,a,b⟩ := Majorant.constants
  have q := mul_le_mul_of_nonneg_right Majorant.leadBound.le (norm_nonneg (F z g x))
  split at u <;> linarith
theorem bothRates {F₀ F₁ : Map3} {G₀ G₁ : ℂ → ℂ}
    (d₀ : Continuation 0 F₀ G₀) (d₁ : Continuation 1 F₁ G₁)
    (h₀ : Fits (realCoeff G₀) tableEven) (h₁ : Fits (realCoeff G₁) tableOdd) :
    (∃ L : ℝ, 2.8735525338832874 < L ∧ L < 2.8735525338832877 ∧
      Tendsto (fun m : ℕ => (Failure.K 1 (deficit 0) m : ℝ)/m) atTop (𝓝 L)) ∧
    (∃ L : ℝ, 0.6695084489598688 < L ∧ L < 0.6695084489598690 ∧
      Tendsto (fun m : ℕ => (Failure.K 1 (deficit 1) m : ℝ)/m) atTop (𝓝 L)) :=
  ⟨rate0 (d₀.inputs h₀),rate1 (d₁.inputs h₁)⟩
#print axioms bothRates
end Signed
