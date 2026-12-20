import EvenProof.Result
namespace EvenProof
noncomputable section

-- True means an up-step. 'mass' integrates over exactly n fresh independent steps.
def mass (p : ℝ) : ℕ → (List Bool → ℝ) → ℝ
  | 0,f => f []
  | n+1,f => p*mass p n (fun w => f (true::w))+(1-p)*mass p n (fun w => f (false::w))

lemma mass_const (p x : ℝ) (n : ℕ) : mass p n (fun _ => x) = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mass,ih];ring

def peak : List Bool → ℤ
  | [] => 0
  | true::w => max 0 (1+peak w)
  | false::w => max 0 (-1+peak w)
lemma peak_nonneg (w : List Bool) : 0 ≤ peak w := by
  cases w with
  | nil => exact le_rfl
  | cons b w => cases b <;> exact le_max_left _ _

-- A rule either stops or takes one step and uses the corresponding subtree.
-- At the end of a path every rule must stop.
inductive Rule
  | stop
  | wait (up down : Rule)

def selected : Rule → List Bool → ℤ
  | .stop,_ => 0
  | .wait _ _,[] => 0
  | .wait a _,true::w => 1+selected a w
  | .wait _ b,false::w => -1+selected b w

def reward (i : ℕ) (r : Rule) (w : List Bool) : ℝ :=
  if max (i : ℤ) (peak w) - selected r w ≤ 1 then 1 else 0
def win (p : ℝ) (n i : ℕ) (r : Rule) := mass p n (reward i r)
lemma win_wait (p : ℝ) (n i : ℕ) (a b : Rule) :
    win p (n+1) i (.wait a b) =
      p * win p n (i-1) a + (1-p) * win p n (i+1) b := by
  unfold win; rw [mass]
  have up : (fun w => reward i (.wait a b) (true::w)) = reward (i-1) a := by
    funext w
    have e := peak_nonneg w
    simp only [reward,peak,selected]
    split <;> split <;> first | rfl | omega
  have dn : (fun w => reward i (.wait a b) (false::w)) = reward (i+1) b := by
    funext w
    simp only [reward,peak,selected]
    split <;> split <;> first | rfl | omega
  rw [up,dn]

lemma mass_peak (p : ℝ) (n i : ℕ) :
    mass p n (fun w => if peak w ≤ (i:ℤ) then 1 else 0) = S p n i := by
  induction n generalizing i with
  | zero => simp [mass,peak,S]
  | succ n ih =>
    rw [mass]
    have dn : (fun w => if peak (false::w) ≤ (i:ℤ) then (1:ℝ) else 0) =
        (fun w => if peak w ≤ (↑(i+1:ℕ):ℤ) then (1:ℝ) else 0) := by
      funext w; simp only [peak];split <;> split <;> first | rfl | omega
    rw [dn,ih]
    cases i with
    | zero =>
      have a : (fun w => if peak (true::w) ≤ (↑(0:ℕ):ℤ) then (1:ℝ) else 0) = fun _ => 0 := by
        funext w; have e := peak_nonneg w; simp only [peak];split <;> first | rfl | omega
      rw [a,mass_const,S];ring
    | succ i =>
      have a : (fun w => if peak (true::w) ≤ (↑(i+1:ℕ):ℤ) then (1:ℝ) else 0) =
          (fun w => if peak w ≤ (i:ℤ) then (1:ℝ) else 0) := by
        funext w; simp only [peak];split <;> split <;> first | rfl | omega
      rw [a,ih,S]

lemma win_stop {p : ℝ} (hu : p < 1) (n i : ℕ) :
    win p n i .stop = if i ≤ 1 then pay p n else 0 := by
  unfold win
  split
  · have h : reward i .stop = (fun w => if peak w ≤ (↑(1:ℕ):ℤ) then 1 else 0) := by
      funext w; simp only [reward,selected];split <;> split <;> first | rfl | omega
    rw [h,mass_peak,survivalPay p hu]
  · have h : reward i .stop = (fun _ => 0) := by
      funext w; simp only [reward,selected];split <;> first | rfl | omega
    rw [h,mass_const]

variable {p : ℝ}

lemma stop_le (hp : 0 < p) (hu : p < 1) (n i : ℕ) :
    win p n i .stop ≤ val p n i := by
  rw [win_stop hu]
  by_cases h : i ≤ 1
  · rw [if_pos h]
    have r (k : ℕ) : pay p k ≤ val p k 1 := by
      cases k with
      | zero => exact le_rfl
      | succ k => unfold val;rw [V,if_pos rfl];exact le_max_left _ _
    have s (k : ℕ) : pay p k ≤ val p k 0 := by
      induction k with
      | zero => exact le_rfl
      | succ k ih =>
        apply le_trans _ (valStep p k 0)
        have u : pay p (k+1) ≤ pay p k := by
          rw [←survivalPay p hu,←survivalPay p hu]
          apply sub_nonneg.mp
          rw [dropS]
          exact mul_nonneg hp.le (nonnegR hp hu k 1)
        apply u.trans
        change pay p k ≤ p*val p k 0+(1-p)*val p k 1
        linarith only [mul_le_mul_of_nonneg_left ih hp.le,
          mul_le_mul_of_nonneg_left (r k) (by linarith : 0 ≤ 1-p)]
    interval_cases i
    · exact s _
    · exact r _
  · rw [if_neg h]; exact valpos hp hu n i

theorem optimal (hp : 0 < p) (hu : p < 1) (n i : ℕ) :
    (∀ r, win p n i r ≤ val p n i) ∧ ∃ r, win p n i r = val p n i := by
  induction n generalizing i with
  | zero =>
    have f (r : Rule) : win p 0 i r = val p 0 i := by
      cases r <;> simp [win,mass,reward,peak,selected,val,V]
    exact ⟨fun r => (f r).le, .stop, f .stop⟩
  | succ n ih =>
    constructor
    · intro r
      cases r with
      | stop => exact stop_le hp hu _ _
      | wait a b =>
        rw [win_wait]
        apply le_trans _ (valStep p n i)
        exact add_le_add (mul_le_mul_of_nonneg_left ((ih _).1 a) hp.le)
          (mul_le_mul_of_nonneg_left ((ih _).1 b) (by linarith))
    · obtain ⟨a,ha⟩ := (ih (i-1)).2
      obtain ⟨b,hb⟩ := (ih (i+1)).2
      have eq : win p (n+1) i (.wait a b) = P p (val p n) i := by rw [win_wait,ha,hb]; rfl
      by_cases h : i=1 ∧ P p (val p n) i ≤ pay p (n+1)
      · refine ⟨.stop,?_⟩
        rw [win_stop hu,if_pos h.1.le]
        unfold val
        rw [V,if_pos h.1];exact (max_eq_left h.2).symm
      · refine ⟨.wait a b,?_⟩
        rw [eq]
        unfold val
        rw [V]
        split
        · rename_i e
          exact (max_eq_right (le_of_not_ge (fun x => h ⟨e,x⟩))).symm
        · rfl

def BestStop (p : ℝ) (n : ℕ) : Prop :=
  ∀ r : Rule, win p n 1 r ≤ win p n 1 .stop

theorem iff_cutoff (hp : 0 < p) (hu : p < 1) (n : ℕ) (hn : 4 ≤ n) :
    BestStop p n ↔ p ≤ cutoff n := by
  rw [←threshold hp hu hn]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  have h : val p (k+1) 1 = max (pay p (k+1)) (W (pay p) p (k+1)) := by
    unfold val;rw [V,if_pos rfl];rfl
  obtain ⟨a,b⟩ := optimal hp hu (k+1) 1
  have s : win p (k+1) 1 .stop = pay p (k+1) := by rw [win_stop hu,if_pos le_rfl]
  constructor
  · intro e
    obtain ⟨r,hr⟩ := b
    have l := e r
    rw [hr,h,s] at l
    exact (le_max_right _ _).trans l
  · intro e r
    rw [s]
    exact (a r).trans (by rw [h,max_eq_left e])

/-- A simultaneous statement in terms of optimal decisions and strictly nested cutoffs. -/
theorem allaart :
    ∃ f : ℕ → ℝ, ∀ m, 2 ≤ m →
      (0 < f (2*m) ∧ f (2*m) < 1/2) ∧
      f (2*m) < f (2*m+2) ∧
      ∀ p : ℝ, 0 < p → p < 1 → (BestStop p (2*m) ↔ p ≤ f (2*m)) := by
  refine ⟨cutoff, ?_⟩
  intro m hm
  have hn : 4 ≤ 2*m := by omega
  exact ⟨⟨(root hn).1,(root hn).2.1⟩,strict_even m hm,fun _ hp hu => iff_cutoff hp hu _ hn⟩
#print axioms allaart
end
end EvenProof
