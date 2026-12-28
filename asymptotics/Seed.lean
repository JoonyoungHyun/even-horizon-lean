set_option maxHeartbeats 10000000
set_option maxRecDepth 60000
def rd (v : List Nat) (i : Nat) := v[i]?.getD 0
def step (a : Nat) (v : List Nat) (i : Nat) := a*rd v (i-1)+(1000000-a)*rd v (i+1)
def tab (a N : Nat) : Nat → List Nat × List Nat
| 0 => (List.replicate (N+2) 1,List.ofFn fun i : Fin (N+2) => if i.val ≤ 1 then 1 else 0)
| n+1 =>
 let t := tab a N n
 let s := List.ofFn fun i : Fin (N+2) => if i.val = 0 then (1000000-a)*rd t.1 1 else step a t.1 i.val
 (s,List.ofFn fun i : Fin (N+2) => if i.val = 1 then max (rd s 1) (step a t.2 1) else step a t.2 i.val)
def G (a n : Nat) := step a (tab a 100 (n-1)).2 1
def H (a n : Nat) := rd (tab a 100 n).1 1

theorem seed : G 494619 100 < H 494619 100 ∧
   ∀ i : Fin 48, H 494619 (2*(i.val+2)) < G 494619 (2*(i.val+2)) := by decide +kernel
#print axioms seed
