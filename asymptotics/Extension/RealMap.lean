import Extension.Recede
import Extension.Parameters
import Extension.Branch
open Real EvenProof Filter
noncomputable section
namespace Signed.Scaled
def och (p n : ℝ) (r : ℝ × ℝ) (i : ℕ) :=
  let s := shift p n r i
  common p s.2 + s.1 * oddR p (n-i)
def eqn (e : ℕ) (p n : ℝ) (r : ℝ × ℝ) :=
  if e = 1 then och p n r 0 else
  common p r.2+r.1*evenR p n -
  (w2 p * och p n r 2 + w3 p * och p n r 3 + w4 p * och p n r 4)
def normal (e : ℕ) (p t : ℝ) :=
  t*(da p+db p)/2 * (if e=1 then 1 else 1-(w2 p+w3 p+w4 p))
def fixed (e : ℕ) (t g x : ℝ) :=
  let p := trial t x
  x - eqn e p (index t) (mass0 t g x,vote t g x) / normal e p t
theorem identity {p : ℝ} (l : 0.49 ≤ p) (h : p < 1/2) (e : ℕ) {m : ℕ} (hm : 4 ≤ m) :
    eqn e p m (pair p m) = balance e m p := by
  have a (i : ℕ) (hi : i ≤ m) : och p m (pair p m) i = analyticB p (m-i) := by
    unfold och
    rw [shifts l h hi,←Nat.cast_sub hi]
    simp only [pair,analyticB,majority,mass_closed]
  rw [eqn,balance,a 0 (by omega),a 2 (by omega),a 3 (by omega),a 4 hm]
  simp only [Nat.sub_zero,pair,analyticA,majority,mass_closed]
theorem fixedFormula {p : ℝ} (l : 0.49 ≤ p) (h : p < 1/2) (e : ℕ) {m : ℕ} (hm : 4 ≤ m) :
    let x := √(m:ℝ)*bias p
    fixed e (t m) (corr m) x = x-balance e m p / normal e p (t m) := by
  obtain ⟨a,b,c,d⟩ := param (m:=m) (by omega) p
  dsimp only [fixed]
  rw [a,b,c,d,←identity l h e hm]
  rfl
def Extends (e : ℕ) (F : Map3) := ∀ s g x : ℝ, 0 < s → s < 1/5 →
   0 ≤ g → g < 7/200 → |x| < 0.26 → F s g x = fixed e s g x
theorem link {F : Map3} {e : ℕ} (h : Extends e F) : RealLink e F := by
  filter_upwards [eventually_ge_atTop 26] with m hm
  intro p a b q x hx
  obtain ⟨u,v,l,k⟩ := Signed.range (m:=(m:ℝ)) (by exact_mod_cast (by omega : 25 < m))
  rw [h _ _ _ u v l k hx]
  have r := fixedFormula a b e (m:=m) (by omega)
  dsimp only at r
  rw [q,zero_div,sub_zero] at r
  exact congrArg Complex.ofReal r
#print axioms fixedFormula
#print axioms link
end Signed.Scaled
