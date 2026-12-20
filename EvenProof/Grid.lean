import EvenProof.Gradient
namespace EvenProof

def rc (p : ℚ) (j : ℕ) : ℚ := (j.centralBinom : ℚ)/(j+1)*(p*(1-p))^j
def ru (p : ℚ) : ℕ → ℚ
  | 0 => 1
  | j+1 => ru p j - rc p j * ((4*j+2)/(j+2)) * p^2
def rpay (p : ℚ) (n : ℕ) := ru p (n/2)
def readV (v : List ℚ) (i : ℕ) := v[i]?.getD 0
def cont (p : ℚ) (v : List ℚ) (i : ℕ) := p*readV v (i-1)+(1-p)*readV v (i+1)
def vec (p : ℚ) (N : ℕ) : ℕ → List ℚ
  | 0 => List.ofFn fun i : Fin (N+2) => if i.val ≤ 1 then 1 else 0
  | n+1 =>
    let v := vec p N n
    let r := rpay p (n+1)
    List.ofFn fun i : Fin (N+2) => if i.val = 1 then max r (cont p v i.val) else cont p v i.val

def rW (p : ℚ) (n : ℕ) := cont p (vec p n (n-1)) 1

lemma castPay (p : ℚ) (n : ℕ) : (rpay p n : ℝ) = pay p n := by
  unfold rpay pay
  generalize n/2=j
  induction j with
  | zero => simp [ru,u]
  | succ j ih => rw [ru,u];push_cast; rw [ih];simp [rc,C]

lemma castVec (p : ℚ) (N n i : ℕ) (h : i+n ≤ N+1) :
    (readV (vec p N n) i : ℝ) = V (pay p) p n i := by
  induction n generalizing i with
  | zero =>
    rw [vec,readV]
    simp only [List.getElem?_ofFn,dif_pos (show i<N+2 by omega),Option.getD_some,V]
    split <;> norm_num
  | succ n ih =>
    rw [vec,readV]
    simp only [List.getElem?_ofFn,dif_pos (show i<N+2 by omega),Option.getD_some,V]
    have e : (cont p (vec p N n) i : ℝ) = P p (V (pay p) p n) i := by
      unfold cont P;push_cast;rw [ih _ (by omega),ih _ (by omega)]
    split <;> simp [Rat.cast_max,e,castPay]

lemma castW (p : ℚ) (n : ℕ) (h : 1 ≤ n) : (rW p n : ℝ) = W (pay p) p n := by
  unfold rW cont W P
  push_cast
  rw [castVec _ _ _ _ (by omega),castVec _ _ _ _ (by omega)]

-- Endpoint integers copied from the supplied EvenHorizon.lean.
def witnesses : List Nat :=
[
        468989,471448,474706,477526,479846,481753,483307,
        484536,485545,486398,487131,487767,488327,488823,
        489266,489665,490027,490356,490658,490935,491191,
        491429,491649,491855,492047,492228,492398,492557,
        492708,492851,492987,493115,493237,493354,493465,
        493571,493672,493769,493862,493951,494037,494119,
        494199,494275,494349,494420,494488,494555,494619]
def left (j : ℕ) := witnesses[j-2]?.getD 0

def gr (a : ℕ) : ℚ := a/1000000
def leftR (j : ℕ) := gr (left j)
def rightR (j : ℕ) := gr (left j + 1)

theorem certified : ∀ i : Fin 49, let j := i.val+2
    0 < leftR j ∧ leftR j < rightR j ∧ rightR j < 1/2 ∧
    rW (leftR j) (2*j) < rpay (leftR j) (2*j) ∧
    rpay (rightR j) (2*j) < rW (rightR j) (2*j) ∧
    (j < 50 → rightR j < leftR (j+1)) ∧ (j = 50 → 49/100 < leftR j) := by native_decide

end EvenProof
