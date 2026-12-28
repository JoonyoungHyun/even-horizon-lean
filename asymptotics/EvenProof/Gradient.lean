import EvenProof.Killed
namespace EvenProof
noncomputable section

def u (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => u p j - C p j * ((4*j+2)/(j+2)) * p^2
def pay (p : ℝ) (n : ℕ) := u p (n/2)
def base (p : ℝ) := F (pay p) p
def vThree (p : ℝ) : ℕ → ℝ
  | 0 => 1-p^2*(1-p)
  | 1 => 1-p^2
  | 2 => 3*p^2*(1-p)+p*(1-p)^2
  | 3 => p^2
  | 4 => p^3
  | _ => 0
variable {p : ℝ}
theorem three (_lo : 0.49 ≤ p) (hi : p ≤ 0.5) (i : ℕ) :
    base p 0 i = vThree p i := by
  have r : V (pay p) p 2 1 = 1-p^2 := by
    norm_num [V,P,pay,u,C]
    linarith
  have s : V (pay p) p 3 1 = 1-p^2 := by
    rw [V, if_pos rfl,P]
    norm_num [V,P,pay,u,C,max_eq_left (show p ≤ 1 by linarith)]
    linarith
  unfold base
  rw [F]
  match i with
  | 0 =>
    change V (pay p) p (2+1) 0 = _
    rw [V,if_neg (by decide),P,r]
    norm_num [V,P,pay,u,C,vThree,max_eq_left (show p ≤ 1 by linarith)]
    ring
  | 1 => exact s
  | 2 =>
    rw [V,if_neg (by decide),P,r]
    norm_num [V,P,pay,u,C,vThree,max_eq_left (show p ≤ 1 by linarith)]
    ring
  | k+5 =>
    have e (n j : ℕ) (h : n+1 < j) : V (pay p) p n j = 0 := by
      induction n generalizing j with
      | zero => rw [V,if_neg (by omega)]
      | succ n ih =>
        rw [V,if_neg (by omega),P,ih _ (by omega),ih _ (by omega)];ring
    exact e _ _ (by omega)
  | 3 | 4 =>
    all_goals norm_num [V,P,pay,u,C,vThree,max_eq_left (show p ≤ 1 by linarith)]; ring

def mix (p : ℝ) (n i : ℕ) :=
    p*(2*p-1)*R p n i + (p-1)*(2*p-1)*R p (n+1) i +
    (p^2-3*p+1)*R p (n+2) i + (1-p)*R p (n+3) i + R p (n+4) i

theorem grad (lo : 0.49 ≤ p) (hi : p ≤ 0.5) (n i : ℕ) :
    p*(base p n i-base p n (i+1)) = mix p n i := by
  induction n generalizing i with
  | zero =>
    rw [three lo hi,three lo hi]
    match i with
    | k+5 =>
      have out (n j : ℕ) (h : n < j) : R p n j = 0 := by
        induction n generalizing j with
        | zero => rw [R,if_neg (by omega)]
        | succ n ih =>
          cases j with
          | zero => omega
          | succ j => rw [R, ih _ (by omega),ih _ (by omega)]; ring
      change p*(0-0)=_
      unfold mix; repeat rw [out _ (k+5) (by omega)]
      ring
    | 0 | 1 | 2 | 3 | 4 =>
      all_goals norm_num [mix,R,vThree]; first | exact Or.inl trivial | (ring_nf; simp) | ring
  | succ n ih =>
    have f (j : ℕ) : base p (n+1) j = P p (base p n) j := by unfold base;rw [F]
    rw [f,f]; unfold P
    cases i with
    | zero =>
      have h : mix p (n+1) 0 = (1-p)*mix p n 1 := by
        simp only [mix,R];ring
      rw [h,←ih];simp;ring
    | succ i =>
      have h : mix p (n+1) (i+1) = p*mix p n i+(1-p)*mix p n (i+2) := by
        simp only [mix,R];ring
      rw [h,←ih,←ih];simp;ring

lemma stepF (lo : 0.49 ≤ p) (hi : p ≤ 0.5) (n : ℕ) :
    p*(base p n 1-base p (n+1) 1) = mix p (n+1) 0-p*mix p n 0 := by
  rw [←grad lo hi,←grad lo hi]
  have h : base p (n+1) = P p (base p n) := by unfold base;rw [F]
  rw [h]; unfold P; norm_num;ring
end
end EvenProof
