import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace EvenProof
def P (p : ℝ) (v : ℕ → ℝ) (i : ℕ) := p*v (i-1)+(1-p)*v (i+1)
-- Rows correspond to t = 0,...,18. Each entry bounds a premium in millionths of C p m.
-- False is the localization barrier, true is the two-step difference barrier.
def table : Bool → List (List ℕ)
  | false => [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [0, 180000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [91800, 0, 90000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [45900, 360000, 0, 45000, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [206091, 22950, 202500, 0, 22500, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [114521, 540000, 11475, 112500, 0, 11250, 0, 0, 0, 0, 0, 0, 0],
     [331516, 62998, 326250, 5738, 61875, 0, 5625, 0, 0, 0, 0, 0],
     [197257, 720000, 34368, 194063, 2869, 33750, 0, 2813, 0, 0, 0],
     [463856, 115813, 457032, 18619, 113907, 1435, 18282, 0, 1407, 0],
     [289835, 900000, 67216, 285470, 10027, 66095, 718, 9845, 0],
     [601020, 178526, 592735, 38622, 175783, 5373, 37970, 359],
     [389773, 1080000, 108574, 384259, 21998, 106877, 2866],
     [741789, 249174, 732130, 65286, 245568, 12432],
     [495482, 1260000, 157230, 488849, 38859],
     [885387, 326356, 874425, 98045],
     [605872, 1440000, 212201],
     [1031278, 409037]]
  | true => [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [0, 540859, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [275839, 0, 270430, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [137920, 520057, 0, 135215, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [332810, 68960, 327636, 0, 67608, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [200885, 500055, 34480, 197622, 0, 33804, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [353462, 117683, 348839, 17240, 115713, 0, 16902, 0, 0, 0, 0, 0, 0, 0],
     [235573, 480822, 67462, 232276, 8620, 66308, 0, 8451, 0, 0, 0, 0, 0],
     [360650, 151518, 356549, 38041, 149292, 4310, 37380, 0, 4226, 0, 0, 0],
     [256084, 462329, 94780, 252921, 21176, 93336, 2155, 20803, 0, 2113, 0],
     [361269, 175432, 357625, 57978, 173129, 11666, 57070, 1078, 11458, 0],
     [268351, 444547, 116705, 265377, 34822, 115100, 6372, 34264, 539],
     [358211, 192528, 354962, 75764, 190239, 20597, 74682, 3456],
     [275370, 427449, 134146, 272601, 48181, 132461, 12027],
     [352931, 204758, 350025, 91164, 202531, 30104],
     [278845, 411008, 147961, 276278, 60634],
     [346249, 213403, 343643, 104298],
     [279826, 395200, 158851],
     [338667, 219339]]
def T (b : Bool) (t i : ℕ) := ((table b)[t]?.getD [])[i]?.getD 0
theorem node : ∀ b : Bool, ∀ t : Fin 18, ∀ i : Fin 19, i.val+t.val ≤ 18 →
    50*T b t (i.val-1) + 50*T b t (i.val+1) ≤ 100*T b (t.val+1) i ∧
    49*T b t (i.val-1) + 51*T b t (i.val+1) ≤ 100*T b (t.val+1) i := by decide +kernel
theorem obs : ∀ l : Fin 10, 1 ≤ l.val →
    180000*(9-l.val) ≤ T false (19-2*l.val) 1 ∧
    380000*26^l.val ≤ T true (19-2*l.val) 1 * 25^l.val := by decide +kernel
theorem last : T false 18 1 < 520000 ∧ T true 18 1 < 220000 := by decide +kernel

theorem Pmono {p : ℝ} (lo : 0.49 ≤ p) (hi : p ≤ 0.5) {v : ℕ → ℝ} {M : ℝ} {i : ℕ}
    (a : v (i-1) ≤ M) (b : v (i+1) ≤ M) : P p v i ≤ M := by
  unfold P
  nlinarith [mul_le_mul_of_nonneg_left a (by linarith : 0 ≤ p),
    mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ 1-p)]

theorem barrier {p M c : ℝ} (lo : 0.49 ≤ p) (hi : p ≤ 0.5) (hc : 0 < c)
    (b : Bool) (X : ℕ → ℕ → ℝ) (ini : ∀ i, X 0 i ≤ M)
    (step : ∀ t, t < 18 → ∀ i, X (t+1) i ≤ P p (X t) i ∨
       X (t+1) i ≤ M + (T b (t+1) i : ℝ)*c) :
    X 18 1 ≤ M + (T b 18 1 : ℝ)*c := by
  suffices h : ∀ t, t ≤ 18 → ∀ i, i+t ≤ 19 → X t i ≤ M + (T b t i : ℝ)*c from h 18 le_rfl 1 le_rfl
  intro t
  induction t with
  | zero =>
    intro _ i _
    exact (ini i).trans (le_add_of_nonneg_right (by positivity))
  | succ t ih =>
    intro ht i h
    rcases step t ht i with he | he
    · apply he.trans
      have e := node b ⟨t, ht⟩ ⟨i,by omega⟩ (by simp; omega)
      simp only at e
      obtain ⟨e1,e2⟩ := e
      have h1 : 50*(T b t (i-1) : ℝ)+50*(T b t (i+1) : ℝ) ≤ 100*(T b (t+1) i : ℝ) := by exact_mod_cast e1
      have h2 : 49*(T b t (i-1) : ℝ)+51*(T b t (i+1) : ℝ) ≤ 100*(T b (t+1) i : ℝ) := by exact_mod_cast e2
      have h3 : p*(T b t (i-1) : ℝ)+(1-p)*(T b t (i+1) : ℝ) ≤ T b (t+1) i := by
        linarith only [mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr lo),
          mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hi)]
      unfold P
      linarith only [mul_le_mul_of_nonneg_left (ih (by omega) (i-1) (by omega)) (by linarith : 0 ≤ p),
        mul_le_mul_of_nonneg_left (ih (by omega) (i+1) (by omega)) (by linarith : 0 ≤ 1-p),
        mul_le_mul_of_nonneg_right h3 hc.le]
    · exact he
end EvenProof

