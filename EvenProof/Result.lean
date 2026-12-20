import EvenProof.Grid
import EvenProof.Small
import EvenProof.High
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
namespace EvenProof
noncomputable section
theorem contD (n : ℕ) : Continuous (fun p => D p n) := by
  have cp (i : ℕ) : Continuous (fun p => pay p i) := by
    unfold pay; generalize i/2=j
    induction j with
    | zero => exact continuous_const
    | succ j ih =>
      simp only [u,C]
      exact ih.sub (((continuous_const.mul ((continuous_id.mul
        (continuous_const.sub continuous_id)).pow _)).mul continuous_const).mul (continuous_id.pow _))
  have cv (t i : ℕ) : Continuous (fun p => V (pay p) p t i) := by
    induction t generalizing i with
    | zero => exact continuous_const
    | succ t ih =>
      have c : Continuous (fun p => P p (V (pay p) p t) i) :=
        (continuous_id.mul (ih _)).add ((continuous_const.sub continuous_id).mul (ih _))
      by_cases h : i=1
      · simp only [V,if_pos h];exact (cp _).max c
      · simp only [V,if_neg h];exact c
  exact Continuous.sub ((continuous_id.mul (cv (n-1) (1-1))).add
      ((continuous_const.sub continuous_id).mul (cv (n-1) (1+1)))) (cp n)

lemma d_zero (n : ℕ) (_h : 0 < n) : D 0 n = -1 := by
  have e (j i : ℕ) (a : 2 ≤ i) : V (pay 0) 0 j i = 0 := by
    induction j generalizing i with
    | zero => rw [V,if_neg (by omega)]
    | succ j ih => rw [V,if_neg (by omega),P,ih (i+1) (by omega)];ring
  have f (j : ℕ) : u 0 j = 1 := by
    induction j with
    | zero => rfl
    | succ j ih => simp [u,ih]
  unfold D W P
  rw [e _ 2 (by decide)]
  simp [pay,f]

def Root (n : ℕ) (p : ℝ) := 0 < p ∧ p < 1/2 ∧ D p n=0

theorem existsRoot (n : ℕ) (hn : 4 ≤ n) : ∃ p, Root n p := by
  have h0 := d_zero n (by omega)
  have h1 := highD (p:=1/2) le_rfl (by norm_num) n hn
  have h := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1/2) (contD n).continuousOn
  obtain ⟨p,⟨a,b⟩,e⟩ := h (show (0:ℝ) ∈ Set.Icc (D 0 n) (D (1/2) n) from ⟨by linarith,h1.le⟩)
  refine ⟨p,lt_of_le_of_ne a ?_,lt_of_le_of_ne b ?_,e⟩
  · intro he; rw [←he] at e;linarith
  · intro he; rw [he] at e;linarith

def cutoff (n : ℕ) : ℝ := if h : 4 ≤ n then Classical.choose (existsRoot n h) else if n ≤ 1 then 1 else 1/2
lemma root {n : ℕ} (h : 4 ≤ n) : Root n (cutoff n) := by
  rw [cutoff,dif_pos h]; exact Classical.choose_spec (existsRoot n h)

theorem threshold {p : ℝ} (hp : 0 < p) (hu : p < 1) {n : ℕ} (hn : 4 ≤ n) :
    W (pay p) p n ≤ pay p n ↔ p ≤ cutoff n := by
  obtain ⟨a,b,c⟩ := root hn
  change D (cutoff n) n = 0 at c
  rw [←sub_nonpos]
  change D p n ≤ 0 ↔ _
  constructor
  · intro h
    by_contra! e
    rcases le_total p (1/2) with he|he
    · linarith only [h,c,strictD a e he (by omega : 0 < n)]
    · exact not_le_of_gt (highD he hu n hn) h
  · intro h
    rcases h.eq_or_lt with rfl|e
    · exact c.le
    · exact (strictD hp e b.le (by omega : 0 < n)).le.trans c.le

theorem strictStop {n : ℕ} (hn : 4 ≤ n) {p : ℝ} (hp : 0 < p) (hu : p < 1)
    (h : W (pay p) p n < pay p n) : p < cutoff n := by
  apply lt_of_le_of_ne ((threshold hp hu hn).mp h.le)
  intro he
  rw [he] at h
  exact (sub_neg.mpr h).ne (root hn).2.2

lemma bracketReal (j : ℕ) (l : 2 ≤ j) (h : j ≤ 50) :
    (leftR j : ℝ) < cutoff (2*j) ∧ cutoff (2*j) < (rightR j : ℝ) ∧
    (j < 50 → (rightR j : ℝ) < (leftR (j+1) : ℝ)) ∧ (j=50 → 0.49 < (leftR j : ℝ)) := by
  have e := certified ⟨j-2,by omega⟩
  dsimp only at e
  rw [show j-2+2=j by omega] at e
  obtain ⟨a,b,c,d,f,g,k⟩ := e
  have la : (0:ℝ) < leftR j := by exact_mod_cast a
  have lb : (leftR j:ℝ) < rightR j := by exact_mod_cast b
  have lc : (rightR j:ℝ) < 1/2 := by simpa using (Rat.cast_lt (K:=ℝ)).mpr c
  refine ⟨strictStop (by omega) la (by linarith) ?_,?_,?_,?_⟩
  · rw [←castW _ _ (by omega),←castPay];exact_mod_cast d
  · apply lt_of_not_ge
    intro hg
    have r := (threshold (la.trans lb) (by linarith) (by omega : 4 ≤ 2*j)).mpr hg
    rw [←castW _ _ (by omega),←castPay] at r
    exact (not_le_of_gt (Rat.cast_lt.mpr f)) r
  · intro hj;exact Rat.cast_lt.mpr (g hj)
  · intro hj
    have r : (49:ℝ)/100 < leftR j := by simpa using (Rat.cast_lt (K:=ℝ)).mpr (k hj)
    linarith

theorem strict_even (m : ℕ) (hm : 2 ≤ m) : cutoff (2*m) < cutoff (2*m+2) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [show 2*m+2=2*(m+1) by omega]
    by_cases h : m < 50
    · have a := bracketReal m hm h.le
      have b := bracketReal (m+1) (by omega) h
      exact a.2.1.trans ((a.2.2.1 h).trans b.1)
    have chain (i k : ℕ) (a : 2 ≤ i) (b : i ≤ k) (c : k ≤ m) :
        cutoff (2*i) ≤ cutoff (2*k) := by
      induction b with
      | refl => exact le_rfl
      | @step j hij e =>
        change i ≤ j at hij
        apply le_trans (e (by omega))
        rw [show 2*(j+1)=2*j+2 by omega]
        apply (ih j (by omega) (by omega)).le
    have r := root (by omega : 4 ≤ 2*m)
    have hi := r.2.1
    have lo : 0.49 ≤ cutoff (2*m) := by
      have b := bracketReal 50 (by decide) le_rfl
      exact ((b.2.2.2 rfl).trans b.1).le.trans (chain 50 m (by omega) (by omega) le_rfl)
    apply strictStop (by omega) r.1 (by linarith)
    apply stepAtCutoff (by omega) lo (by linarith)
    · intro j a b
      have lt := ih j b a
      rw [show 2*j+2=2*(j+1) by omega] at lt
      have hh := lt.trans_le (chain (j+1) m (by omega) (by omega) le_rfl)
      exact le_of_not_ge (fun e => (not_le_of_gt hh)
        ((threshold r.1 (by linarith) (by omega : 4 ≤ 2*j)).mp e))
    · exact (sub_eq_zero.mp r.2.2).symm
#print axioms strict_even
end
end EvenProof
