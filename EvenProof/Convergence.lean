import EvenProof.Walk
import Mathlib.Analysis.SpecificLimits.Basic

/-! Convergence of the full sequence of critical probabilities.
The argument uses X, Z and E from Threshold and no asymptotics for the cutoffs. -/
namespace EvenProof
noncomputable section
open Filter Topology

private def rate (p : ℝ) := 2*p*(1-p) + 1/2

private def factor (p : ℝ) := (1 + rate p)/2

private lemma factors {p : ℝ} (hp : 0 < p) (hb : p < 1/2) :
    0 < factor p ∧ factor p < 1 ∧ rate p ≤ factor p * factor p := by
  have hq : 0 < 1-p := by linarith
  have hr : 0 ≤ rate p := by unfold rate; positivity
  have hr1 : rate p < 1 := by
    unfold rate
    nlinarith [sq_pos_of_pos (sub_pos.mpr hb)]
  unfold factor
  exact ⟨by linarith,by linarith,by nlinarith [sq_nonneg (1-rate p)]⟩

private def Bound (p : ℝ) (n : ℕ) (M : ℝ) : Prop :=
  0 ≤ M ∧ X p n ≤ factor p*M/2 ∧ (∀ i, Z p n i ≤ (1/2:ℝ)^(i+1)*(factor p*M)) ∧ E p n ≤ M

private lemma stepBound {p M L : ℝ} {n : ℕ} (hp : 0 < p) (hb : p < 1/2)
    (h : Bound p n M) (hl : factor p * M ≤ L) (hx : X p (n+1) ≤ factor p*L/2) :
    Bound p (n+1) L := by
  obtain ⟨hm,hx0,hz0,he⟩ := h
  have hq : 0 < 1-p := by linarith
  obtain ⟨hf,hf1,hr⟩ := factors hp hb
  have hl0 := (mul_nonneg hf.le hm).trans hl
  have hrl : rate p*M ≤ factor p*L := by
    apply le_trans (mul_le_mul_of_nonneg_right hr hm)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hl hf.le
  have hz (i : ℕ) : Z p n i ≤ (1/2:ℝ)^(i+1)*M :=
    (hz0 i).trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hm hf1.le) (by positivity))
  have zz (i : ℕ) : Z p (n+1) i ≤ (1/2:ℝ)^(i+1)*(factor p*L) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hrl (by positivity))
    cases i with
    | zero =>
      rw [z_zero]
      unfold rate
      linarith only [mul_le_mul_of_nonneg_left he (mul_pos hp hq).le,hz 1]
    | succ i =>
      rw [z_succ]
      apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (hz i) (mul_pos hp hq).le)
        (hz (i+2)))
      unfold rate
      simp only [Nat.succ_eq_add_one, pow_succ]
      exact le_of_eq (by ring)
  refine ⟨hl0,hx,zz,?_⟩
  rw [e_eq (by linarith : p < 1),d_eq (by linarith : p < 1)]
  exact max_le hl0 (by linarith only [hx0,hz0 0,hl])

private lemma finiteBound {p : ℝ} (hp : 0 < p) (hb : p < 1/2) (n : ℕ) :
    ∃ M, Bound p n M := by
  induction n with
  | zero =>
    refine ⟨0, by simp [Bound,X,Z,E,val,V,S]; linarith⟩
  | succ n ih =>
    obtain ⟨M,h⟩ := ih
    have hf := (factors hp hb).1
    refine ⟨max (factor p*M) (2*X p (n+1)/factor p),stepBound hp hb h (le_max_left _ _) ?_⟩
    have s := (div_le_iff₀ hf).mp (le_max_right (factor p*M) (2*X p (n+1)/factor p))
    linarith only [s]

private lemma drift {p : ℝ} (hp : 0 < p) (hb : p < 1/2) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N,
      p*S p n 0 - (1-p)*S p (n+1) 0 ≤ -δ := by
  have hu : p < 1 := by linarith
  have anti : Antitone (fun n => S p n 0) := by
    have h (n i : ℕ) : S p (n+1) i ≤ S p n i := by
      induction n generalizing i with
      | zero =>
        cases i <;> simp [S]
        linarith
      | succ n ih =>
        cases i with
        | zero =>
          change (1-p)*S p (n+1) 1 ≤ (1-p)*S p n 1
          exact mul_le_mul_of_nonneg_left (ih 1) (by linarith)
        | succ i =>
          change p*S p (n+1) i + (1-p)*S p (n+1) (i+2) ≤ p*S p n i + (1-p)*S p n (i+2)
          exact add_le_add (mul_le_mul_of_nonneg_left (ih i) hp.le)
            (mul_le_mul_of_nonneg_left (ih (i+2)) (by linarith))
    exact antitone_nat_of_succ_le (fun n => h n 0)
  let l := ⨅ n, S p n 0
  have low : 1/2-p ≤ l := by
    apply le_ciInf
    intro n
    cases n with
    | zero => simp [S]; linarith
    | succ n =>
      have mono : Monotone (fun j => S p j 0-S (1/2) j 0) :=
        monotone_nat_of_le_succ (fun j => (sdiff hp hb le_rfl j).2)
      have h := mono (show 1 ≤ n+1 by omega)
      change S p 1 0 - S (1/2) 1 0 ≤ S p (n+1) 0 - S (1/2) (n+1) 0 at h
      have e (a : ℝ) : S a 1 0 = 1-a := by simp [S]
      rw [e,e] at h
      linarith only [h,spos (by norm_num : (0:ℝ)<1/2) (by norm_num) (n+1) 0]
  have lim : Tendsto (fun n => S p n 0) atTop (𝓝 l) :=
    tendsto_atTop_ciInf anti ⟨0, by rintro _ ⟨n,rfl⟩; exact (spos hp hu n 0).le⟩
  have lim' : Tendsto (fun n => S p (n+1) 0) atTop (𝓝 l) :=
    lim.comp (tendsto_add_atTop_nat 1)
  have neg : p*l-(1-p)*l < 0 := by nlinarith
  have h := (lim.const_mul p).sub (lim'.const_mul (1-p))
  refine ⟨-(p*l-(1-p)*l)/2, by linarith, ?_⟩
  exact eventually_atTop.1 (h.eventually (ge_mem_nhds (by linarith)))

/-- For each subfair positive p, strict stopping eventually holds at every horizon. -/
theorem eventually_strict_stop {p : ℝ} (hp : 0 < p) (hb : p < 1/2) :
    ∀ᶠ n in atTop, W (pay p) p n < pay p n := by
  obtain ⟨δ,hd,N,hdn⟩ := drift hp hb
  obtain ⟨M,hm⟩ := finiteBound hp hb N
  have hq : 0 < 1-p := by linarith
  obtain ⟨hf,hf1,hr⟩ := factors hp hb
  have hx {n : ℕ} {L : ℝ} (hn : N ≤ n) (h : Bound p n L) :
      X p (n+1) ≤ factor p * (factor p * L) / 2 - δ := by
    have hs := mul_le_mul_of_nonneg_right hr h.1
    have hxl := h.2.1.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_left h.1 hf1.le) (by norm_num : (0:ℝ) ≤ 2))
    rw [x_eq]
    unfold rate at hs
    linarith only [hs,hdn n hn, mul_le_mul_of_nonneg_left hxl hp.le,
      mul_le_mul_of_nonneg_left h.2.2.2 (mul_pos hp hq).le,
      mul_le_mul_of_nonneg_right hb.le h.1]
  have env (k : ℕ) : Bound p (N+k) (factor p ^ k * M) := by
    induction k with
    | zero => simpa using hm
    | succ k ih =>
      rw [pow_succ',mul_assoc,← Nat.add_assoc]
      exact stepBound hp hb ih le_rfl (by linarith only [hx (Nat.le_add_right N k) ih,hd])
  have lim : Tendsto (fun k : ℕ => factor p ^ k * M) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hf.le hf1).mul_const M
  obtain ⟨K,hK⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds hd))
  refine eventually_atTop.2 ⟨N+K+2,?_⟩
  intro n hn
  let k := n-N-2
  have small : factor p ^ (k+1) * M < δ := hK (k+1) (by dsimp [k]; omega)
  have zz := (env (k+1)).2.2.1 0
  rw [← Nat.add_assoc] at zz
  have small2 := lt_of_le_of_lt (mul_le_of_le_one_left (env (k+1)).1 hf1.le) small
  simp only [Nat.zero_add,pow_one] at zz
  rw [pow_succ',mul_assoc] at small2 zz
  apply sub_neg.mp
  change D p n < 0
  rw [show n = N+k+1+1 by dsimp [k]; omega,d_eq (by linarith : p < 1)]
  linarith only [small2,zz,hx (Nat.le_add_right N k) (env k)]

/-- Allaart's convergence conjecture for the entire sequence, including odd horizons. -/
theorem cutoff_tendsto_half : Tendsto cutoff atTop (𝓝 (1/2 : ℝ)) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    let p : ℝ := max a (1/4)
    have hp : 0 < p := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4) (le_max_right _ _)
    have hb : p < 1/2 := max_lt ha (by norm_num)
    filter_upwards [eventually_ge_atTop 4,eventually_strict_stop hp hb] with n hn hs
    exact lt_of_le_of_lt (le_max_left _ _) (strictStop hn hp (by linarith) hs)
  · intro a ha
    filter_upwards [eventually_ge_atTop 4] with n hn
    exact (root hn).2.1.trans ha

/-- Identify the convergent sequence by optimality against every finite decision tree. -/
theorem allaart_convergence :
    ∃ f : ℕ → ℝ, Tendsto f atTop (𝓝 (1/2 : ℝ)) ∧
      ∀ n : ℕ, 4 ≤ n → ∀ p : ℝ, 0 < p → p < 1 → (BestStop p n ↔ p ≤ f n) :=
  ⟨cutoff,cutoff_tendsto_half,fun n hn _ hp hu => iff_cutoff hp hu n hn⟩

#print axioms eventually_strict_stop
#print axioms cutoff_tendsto_half
#print axioms allaart_convergence
end
end EvenProof
