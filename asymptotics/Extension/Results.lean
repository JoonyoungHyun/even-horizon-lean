import Extension.BoxTransfer
open Filter Topology Real Set Failure
noncomputable section
namespace Signed
theorem growthAndRounding {a : ℕ → ℝ} {c : IJ → ℝ} {p b l r : ℝ} {ε d M : ℕ}
    (hd : 0 < d) (hc : Small c) (hs : Expansion ε M c)
    (ht : TaylorData c a) (hb : Boxes a p b l r) :
    ∃ w ∈ Ioo l r, H c w = 0 ∧ deriv (H c) w < 0 ∧
      Tendsto (fun m : ℕ => (Failure.K d (deficit ε) m : ℝ)/m) atTop (𝓝 ((exp (d*w^2)-1)/d)) ∧
      ∃ R > slope d (w^2), ∀ᶠ m in atTop,
        let v := interp d m (w^2) (fun s => rho c s/2)
        StrictAntiOn v (Icc 0 (ray R m)) ∧
        ∃ x ∈ Ioo 0 (ray R m : ℝ), v x = 0 ∧ Failure.K d (deficit ε) m = ⌊x⌋₊+1 ∧
          (∀ j : ℕ, j ≤ ⌊x⌋₊ → 0 ≤ signed d (deficit ε) j m) ∧
          signed d (deficit ε) (⌊x⌋₊+1) m < 0 := by
  obtain ⟨w,hw,e,h,s⟩ := certified (fromBoxes ht hb)
  exact ⟨w,hw,e,h,limit hd hc hs s,exactRounding hd hc hs s⟩
theorem evenGrowth {a : ℕ → ℝ} {c : IJ → ℝ} {M : ℕ}
    (hc : Small c) (hs : Expansion 0 M c)
    (ht : TaylorData c a) (hb : Boxes a 1.15 1.18 1.163688984814661234 1.163688984814661235) :
    ∃ L : ℝ, 2.8735525338832874 < L ∧ L < 2.8735525338832877 ∧
    Tendsto (fun m : ℕ => (Failure.K 1 (deficit 0) m : ℝ)/m) atTop (𝓝 L) := by
  obtain ⟨w,hw,_,_,t,_⟩ := growthAndRounding (d:=1) (by decide) hc hs ht hb
  have l := evenRate hw.1.le hw.2.le
  exact ⟨_,l.1,l.2,by simpa only [Nat.cast_one,one_mul,div_one] using t⟩
theorem oddGrowth {a : ℕ → ℝ} {c : IJ → ℝ} {M : ℕ}
    (hc : Small c) (hs : Expansion 1 M c)
    (ht : TaylorData c a) (hb : Boxes a 0.70 0.74 0.715911475785501279 0.715911475785501280) :
    ∃ L : ℝ, 0.6695084489598688 < L ∧ L < 0.6695084489598690 ∧
    Tendsto (fun m : ℕ => (Failure.K 1 (deficit 1) m : ℝ)/m) atTop (𝓝 L) := by
  obtain ⟨w,hw,_,_,t,_⟩ := growthAndRounding (d:=1) (by decide) hc hs ht hb
  have l := oddRate hw.1.le hw.2.le
  exact ⟨_,l.1,l.2,by simpa only [Nat.cast_one,one_mul,div_one] using t⟩
#print axioms growthAndRounding
#print axioms evenGrowth
#print axioms oddGrowth
end Signed
