import Extension.Checks
import Extension.UniformDisk
import Extension.RegularDensity
open Filter Topology Set Failure Real
noncomputable section
namespace Signed
def table (e : ℕ) := if e = 0 then tableEven else tableOdd
def lo (e : ℕ) : ℝ := if e = 0 then 1.163688984814661234 else 0.715911475785501279
def hi (e : ℕ) : ℝ := if e = 0 then 1.163688984814661235 else 0.715911475785501280
def mid (e : ℕ) : ℝ := if e = 0 then 1.15 else 0.7
def stop (e : ℕ) : ℝ := if e = 0 then 1.18 else 0.74
structure Inputs (e : ℕ) (F : Map3) (G : ℂ → ℂ) : Prop where
  control : Control F
  link : RealLink e F
  density : ExtensionH (coeffs (rootY F)) G
  coeff : Fits (realCoeff G) (table e)
theorem growth {e d : ℕ} {F : Map3} {G : ℂ → ℂ} (he : e ≤ 1) (hd : 0 < d)
    (q : Inputs e F G) :
    ∃ w ∈ Ioo (lo e) (hi e), H (coeffs (rootY F)) w = 0 ∧
      deriv (H (coeffs (rootY F))) w < 0 ∧
      Tendsto (fun m : ℕ => (Failure.K d (deficit e) m : ℝ)/m) atTop (𝓝 ((exp (d*w^2)-1)/d)) ∧
      ∃ R > slope d (w^2), ∀ᶠ m in atTop,
        let v := interp d m (w^2) (fun s => rho (coeffs (rootY F)) s/2)
        StrictAntiOn v (Icc 0 (ray R m)) ∧
        ∃ x ∈ Ioo 0 (ray R m : ℝ), v x = 0 ∧ Failure.K d (deficit e) m = ⌊x⌋₊+1 ∧
          (∀ j : ℕ, j ≤ ⌊x⌋₊ → 0 ≤ signed d (deficit e) j m) ∧
          signed d (deficit e) (⌊x⌋₊+1) m < 0 := by
  have b : Boxes (realCoeff G) (mid e) (stop e) (lo e) (hi e) := by
    interval_cases e
    · exact evenBoxes q.coeff
    · exact oddBoxes q.coeff
  obtain ⟨s,M,r⟩ := rootSeries he q.control.disk q.link q.control.joint.slices
  exact growthAndRounding hd s r (regularTaylor q.density) b
theorem rate0 {F : Map3} {G : ℂ → ℂ} (q : Inputs 0 F G) :
    ∃ L : ℝ, 2.8735525338832874 < L ∧ L < 2.8735525338832877 ∧
    Tendsto (fun m : ℕ => (Failure.K 1 (deficit 0) m : ℝ)/m) atTop (𝓝 L) := by
  obtain ⟨w,hw,_,_,t,_⟩ := growth (d:=1) (by decide) (by decide) q
  have l := evenRate hw.1.le hw.2.le
  exact ⟨_,l.1,l.2,by simpa only [Nat.cast_one,one_mul,div_one] using t⟩
theorem rate1 {F : Map3} {G : ℂ → ℂ} (q : Inputs 1 F G) :
    ∃ L : ℝ, 0.6695084489598688 < L ∧ L < 0.6695084489598690 ∧
    Tendsto (fun m : ℕ => (Failure.K 1 (deficit 1) m : ℝ)/m) atTop (𝓝 L) := by
  obtain ⟨w,hw,_,_,t,_⟩ := growth (d:=1) (by decide) (by decide) q
  have l := oddRate hw.1.le hw.2.le
  exact ⟨_,l.1,l.2,by simpa only [Nat.cast_one,one_mul,div_one] using t⟩
#print axioms growth
#print axioms rate0
#print axioms rate1
end Signed
