import Extension.Second
open Filter Topology Real
noncomputable section
namespace Signed
def Gap (F : ℕ → ℕ → ℝ) (a b : ℝ) : Prop :=
  (∀ e : ℕ, e ≤ 1 → Tendsto (F e) atTop (𝓝 a)) ∧
  ∃ g : ℕ → ℝ, Tendsto g atTop (𝓝 b) ∧
    ∀ᶠ m in atTop, F 0 m-F 1 m = g m*(y 0 m-y 1 m)
namespace Gap
variable {F G : ℕ → ℕ → ℝ} {a b c d : ℝ}
lemma fixed {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 a)) : Gap (fun _ => f) a 0 := by
  exact ⟨fun _ _ => h,fun _ => 0,tendsto_const_nhds,Eventually.of_forall fun m => by ring⟩
lemma num (a : ℝ) : Gap (fun _ _ => a) a 0 := fixed tendsto_const_nhds
lemma sub (h : Gap F a b) (k : Gap G c d) : Gap (fun e m => F e m-G e m) (a-c) (b-d) := by
  obtain ⟨f,g,t,s⟩ := h
  obtain ⟨v,w,u,r⟩ := k
  refine ⟨fun e he => (f e he).sub (v e he),_,t.sub u,?_⟩
  filter_upwards [s,r] with m l j
  linear_combination l-j
lemma add (h : Gap F a b) (k : Gap G c d) : Gap (fun e m => F e m+G e m) (a+c) (b+d) := by
  obtain ⟨f,g,t,s⟩ := h
  obtain ⟨v,w,u,r⟩ := k
  refine ⟨fun e he => (f e he).add (v e he),_,t.add u,?_⟩
  filter_upwards [s,r] with m l j
  linear_combination l+j
lemma mul (h : Gap F a b) (k : Gap G c d) : Gap (fun e m => F e m*G e m) (a*c) (b*c+a*d) := by
  obtain ⟨f,g,t,s⟩ := h
  obtain ⟨v,w,u,r⟩ := k
  refine ⟨fun e he => (f e he).mul (v e he),_,(t.mul (v 0 (by decide))).add ((f 1 le_rfl).mul u),?_⟩
  filter_upwards [s,r] with m l j
  linear_combination G 0 m*l+F 1 m*j
lemma inv (h : Gap F a b) (ha : a ≠ 0) : Gap (fun e m => (F e m)⁻¹) a⁻¹ (-b/(a*a)) := by
  obtain ⟨f,g,t,s⟩ := h
  have l := f 0 (by decide)
  have r := f 1 le_rfl
  refine ⟨fun e he => (f e he).inv₀ ha,_,t.neg.div (l.mul r) (mul_ne_zero ha ha),?_⟩
  filter_upwards [s,l.eventually (isOpen_ne.mem_nhds ha),r.eventually (isOpen_ne.mem_nhds ha)] with m i j k
  change F 0 m ≠ 0 at j
  change F 1 m ≠ 0 at k
  field_simp
  linarith
lemma div (h : Gap F a b) (k : Gap G c d) (hc : c ≠ 0) :
    Gap (fun e m => F e m/G e m) (a/c) (b*c⁻¹+a*(-d/(c*c))) := by
  simpa only [div_eq_mul_inv] using h.mul (k.inv hc)
lemma sq (h : Gap F a b) : Gap (fun e m => F e m^2) (a*a) (b*a+a*b) := by
  simpa only [pow_two] using h.mul h
lemma arg {x : ℝ} (v : ∀ e : ℕ, e ≤ 1 → Tendsto (y e) atTop (𝓝 x)) : Gap y x 1 :=
  ⟨v,fun _ => 1,tendsto_const_nhds,Eventually.of_forall fun m => by ring⟩
lemma probability : Gap prob (1/2) 0 := by
  have t := t_lim.div_const (-2)
  rw [zero_div] at t
  refine ⟨fun _ h => p_lim h,_,t,?_⟩
  filter_upwards [eventually_gt_atTop 0] with m hm
  have p : (0:ℝ) < m := by exact_mod_cast hm
  rw [Signed.t,rpow_neg p.le,←sqrt_eq_rpow]
  unfold y bias
  field_simp
  ring
end Gap
#print axioms Gap.probability
end Signed
