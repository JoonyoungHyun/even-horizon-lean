import EvenProof.Barrier
namespace EvenProof

-- Premia at n remaining steps above the three-step baseline.
structure Window (m : ℕ) (p : ℝ) (Y : ℕ → ℕ → ℝ) (B : ℕ → ℝ) : Prop where
  start : ∀ i, Y 3 i = 0
  even : ∀ j, 2 ≤ j → j ≤ m+1 → ∀ i, Y (2*j) i = P p (Y (2*j-1)) i
  odd : ∀ j, 2 ≤ j → j ≤ m → ∀ i, Y (2*j+1) i =
    if i = 1 then max (B j) (P p (Y (2*j)) i) else P p (Y (2*j)) i

variable {m : ℕ} {p c A A' : ℝ} {Y : ℕ → ℕ → ℝ} {B : ℕ → ℝ}

theorem tail (w : Window m p Y B) (lo : 0.49 ≤ p) (hi : p ≤ 0.5)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ j, 2 ≤ j → j ≤ m-9 → B j ≤ M) :
    ∀ n, 3 ≤ n → n ≤ 2*m-16 → ∀ i, Y n i ≤ M := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro hn hu i
    by_cases h : n = 2
    · subst n; exact (w.start i).le.trans hM
    have H : P p (Y n) i ≤ M :=
      Pmono lo hi (ih (by omega) (by omega) _) (ih (by omega) (by omega) _)
    by_cases he : n+1 = 2*((n+1)/2)
    · rw [he,w.even _ (by omega) (by omega),show 2*((n+1)/2)-1=n by omega]; exact H
    · have h' : n=2*(n/2) := by omega
      rw [show n+1=2*(n/2)+1 by omega,w.odd _ (by omega) (by omega),←h']
      split
      · exact max_le (hb _ (by omega) (by omega)) H
      · exact H

theorem zeroTail (w : Window m p Y B) (hb : ∀ j, 2 ≤ j → j ≤ m-9 → B j ≤ 0) :
    ∀ n, 3 ≤ n → n ≤ 2*m-16 → ∀ i, Y n i = 0 := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro hn hu i
    by_cases h : n = 2
    · subst n; exact w.start i
    have H : P p (Y n) i = 0 := by
      simp [P,ih (by omega) (by omega)]
    by_cases he : n+1 = 2*((n+1)/2)
    · rw [he,w.even _ (by omega) (by omega),show 2*((n+1)/2)-1=n by omega]; exact H
    · have h' : n=2*(n/2) := by omega
      rw [show n+1=2*(n/2)+1 by omega,w.odd _ (by omega) (by omega),←h',H,
        max_eq_right (hb _ (by omega) (by omega)),ite_self]

structure GainBounds (m : ℕ) (B : ℕ → ℝ) (A A' c : ℝ) : Prop where
  pos : 0 < c
  jump : B m - A ≤ 1100000*c
  growth : 220000*c ≤ A'-A
  early : ∀ j, 2 ≤ j → j ≤ m-9 → B j ≤ max 0 (B (m-9))
  low : ∀ j, m-9 ≤ j → j < m → 180000*c ≤ B (j+1)-B j
  high : ∀ j, m-9 ≤ j → j < m → B (j+1)-B j ≤ 380000*((26:ℝ)/25)^(m-j)*c

theorem telescope (_hm : 50 ≤ m) (g : GainBounds m B A A' c) :
    ∀ j, m-9 ≤ j → j ≤ m →
      B j ≤ B m - (m-j : ℕ)*180000*c := by
  intro j h hj
  induction hj using Nat.decreasingInduction with
  | self => simp
  | of_succ j hj ih =>
    have r : ((m-j : ℕ):ℝ) = ((m-(j+1) : ℕ):ℝ)+1 := by
      exact_mod_cast (show m-j=m-(j+1)+1 by omega)
    rw [r]
    linarith only [g.low j h hj, ih (by omega)]

-- A positive gain nine indices back would contradict the jump bound.
theorem localize (hm : 50 ≤ m) (lo : 0.49 ≤ p) (hi : p ≤ 0.5)
    (w : Window m p Y B) (g : GainBounds m B A A' c) (tie : Y (2*m) 1 = A) :
    B (m-9) ≤ 0 := by
  by_contra! hp
  let M := B m-1620000*c
  have e : B (m-9) ≤ M := by
    have h := telescope hm g (m-9) le_rfl (by omega)
    rw [show m-(m-9)=9 by omega] at h
    unfold M; push_cast at h; linarith
  have ini := tail w lo hi (hp.le.trans e) (fun j hj hj' =>
    (g.early j hj hj').trans (max_le (hp.le.trans e) e))
  let d := 2*m-18
  have hd : d+18 = 2*m := by unfold d; omega
  have u := barrier lo hi g.pos false (fun t => Y (d+t)) (ini (d+0) (by omega) (by omega))
  have endpt : Y (d+18) 1 ≤ M + (T false 18 1 : ℝ)*c := by
    apply u
    intro t ht i
    dsimp only
    by_cases he : d+(t+1) = 2*((d+t+1)/2)
    · left; rw [he,w.even _ (by omega) (by omega), show 2*((d+t+1)/2)-1=d+t by omega]
    · let j := (d+t)/2
      have hj : 2*j=d+t := by unfold j; omega
      rw [show d+(t+1)=2*j+1 by omega,w.odd _ (by omega) (by omega),hj]
      split
      · subst i
        rcases le_total (B j) (P p (Y (d+t)) 1) with h|h
        · left; exact max_eq_right h |>.le
        right
        rw [max_eq_left h]
        have a := (obs ⟨m-j,by omega⟩ (by simp;omega)).1
        change 180000*(9-(m-j)) ≤ T false (19-2*(m-j)) 1 at a
        rw [show 19-2*(m-j)=t+1 by omega] at a
        have b : (180000:ℝ)*(9-((m-j : ℕ):ℝ)) ≤ T false (t+1) 1 := by
          have z : (↑(180000*(9-(m-j)) : ℕ):ℝ) ≤ T false (t+1) 1 := by exact_mod_cast a
          rw [Nat.cast_mul,Nat.cast_sub (by omega)] at z
          norm_num at z; exact z
        unfold M
        linarith only [telescope hm g j (by omega) (by omega),mul_le_mul_of_nonneg_right b g.pos.le]
      · exact Or.inl le_rfl
  rw [hd,tie] at endpt
  have L : (T false 18 1 : ℝ) < 520000 := by exact_mod_cast last.1
  unfold M at endpt
  linarith only [endpt,g.jump,mul_lt_mul_of_pos_right L g.pos]

theorem shortReturns (hm : 50 ≤ m) (lo : 0.49 ≤ p) (hi : p ≤ 0.5)
    (w : Window m p Y B) (g : GainBounds m B A A' c) (tie : Y (2*m) 1 = A) :
    Y (2*m+2) 1 < A' := by
  have h := localize hm lo hi w g tie
  have Z := zeroTail w fun j a b => (g.early j a b).trans (max_le le_rfl h)
  let d := 2*m-18
  have hd : d+18 = 2*m := by unfold d; omega
  let X := fun t i => Y (d+t+2) i - Y (d+t) i
  have ini : ∀ i, X 0 i ≤ 0 := by
    intro i; unfold X
    rw [Z _ (by omega) (by omega),Z _ (by omega) (by omega),sub_self]
  have endpt : X 18 1 ≤ 0 + (T true 18 1 : ℝ)*c := by
    apply barrier lo hi g.pos true X ini
    intro t ht i
    have r : P p (X t) i = P p (Y (d+t+2)) i - P p (Y (d+t)) i := by
      unfold X P; ring
    rw [r]
    unfold X
    let j := (d+t+1)/2
    have hj : j=(d+t+1)/2 := rfl
    by_cases he : d+(t+1)=2*j
    · left
      rw [show d+(t+1)+2=2*(j+1) by omega, he,w.even _ (by omega) (by omega),
        w.even _ (by omega) (by omega),show 2*(j+1)-1=d+t+2 by omega,
        show 2*j-1=d+t by omega]
    · rw [show d+(t+1)+2=2*(j+1)+1 by omega, show d+(t+1)=2*j+1 by omega,
          w.odd _ (by omega) (by omega),w.odd _ (by omega) (by omega),
          show 2*(j+1)=d+t+2 by omega, show 2*j=d+t by omega]
      split
      · subst i
        have a := (obs ⟨m-j,by omega⟩ (by simp;omega)).2
        change 380000*26^(m-j) ≤ T true (19-2*(m-j)) 1 * 25^(m-j) at a
        rw [show 19-2*(m-j)=t+1 by omega] at a
        have b : 380000*((26:ℝ)/25)^(m-j) ≤ T true (t+1) 1 := by
          rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
          exact_mod_cast a
        have e := (g.high j (by omega) (by omega)).trans (mul_le_mul_of_nonneg_right b g.pos.le)
        rw [zero_add]
        have v := max_sub_max_le_max (B (j+1)) (P p (Y (d+t+2)) 1) (B j) (P p (Y (d+t)) 1)
        rcases le_total (B (j+1)-B j) (P p (Y (d+t+2)) 1-P p (Y (d+t)) 1) with k|k
        · exact Or.inl (v.trans (max_le k le_rfl))
        · exact Or.inr (v.trans (max_le e (k.trans e)))
      · exact Or.inl le_rfl
  unfold X at endpt
  rw [hd,tie] at endpt
  have L : (T true 18 1 : ℝ) < 220000 := by exact_mod_cast last.2
  linarith only [endpt,g.growth,mul_lt_mul_of_pos_right L g.pos]
end EvenProof
