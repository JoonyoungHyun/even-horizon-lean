import Bridge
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


theorem record (m : ℕ) (hm : 50 ≤ m) :
    0.49 ≤ cutoff (2*m) ∧ ∀ j, 2 ≤ j → j < m → cutoff (2*j) < cutoff (2*m) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hh : (_root_.G 494619 100 : ℝ) < _root_.H 494619 100 := Nat.cast_lt.mpr seed.1
    rw [scaledG 100 (by decide) le_rfl,scaledH 100 le_rfl] at hh
    have hp : 0 < p0 := by norm_num [p0]
    have h0 : p0 < cutoff (2*50) := strictStop (by decide) hp p0lt
      (lt_of_mul_lt_mul_left hh (by positivity))
    refine ⟨le_trans (by norm_num [p0] : (0.49:ℝ) ≤ p0) h0.le,?_⟩
    intro j a b
    have e := seed.2 ⟨j-2,by omega⟩
    dsimp only at e
    rw [show j-2+2=j by omega] at e
    have he : (_root_.H 494619 (2*j) : ℝ) < _root_.G 494619 (2*j) := Nat.cast_lt.mpr e
    rw [scaledH _ (by omega),scaledG _ (by omega) (by omega)] at he
    exact lt_trans (lt_of_not_ge (fun h => (not_le_of_gt
      (lt_of_mul_lt_mul_left he (by positivity))) ((threshold hp p0lt (by omega : 4 ≤ 2*j)).mpr h))) h0
  | succ m hm ih =>
    have r := root (by omega : 4 ≤ 2*m)
    have hi := r.2.1
    have hs : cutoff (2*m) < cutoff (2*(m+1)) := by
      apply strictStop (by omega) r.1 (by linarith)
      apply stepAtCutoff hm ih.1 (by linarith)
      · intro j a b
        exact le_of_not_ge (fun e => (not_le_of_gt (ih.2 j a b))
          ((threshold r.1 (by linarith) (by omega : 4 ≤ 2*j)).mp e))
      · exact (sub_eq_zero.mp r.2.2).symm
    refine ⟨ih.1.trans hs.le,?_⟩
    intro j a b
    rcases (Nat.le_of_lt_succ b).eq_or_lt with rfl|lt
    · exact hs
    · exact (ih.2 j a lt).trans hs
#print axioms record
#print axioms threshold
end
end EvenProof
