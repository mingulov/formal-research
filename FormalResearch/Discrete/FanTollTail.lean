import FormalResearch.Discrete.FanTollHoles

/-!
# All sufficiently large even orders fail
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {s q : Law V} {H : Finset V} {u : ℝ} {m M : ℕ}

variable {r x y t : ℕ}

/-- The same number of exceptional rows works throughout the
infinite tail; increase t by one whenever the row budget goes up. -/
theorem toll_tail (v : 1 ≤ a) (p : 1 ≤ m) (e : r = 2^a)
    (f : 2*r+1 ≤ m) (l : y*r < 2*m) (u : 2*m ≤ (y+1)*r)
    (h : 4*r ≤ y+3) (q : y*(r+2)+8 ≥ 8*r^2+r)
    (w : y*(r+2)+r+4 ≥ 8*r^2) :
    cutScan (2*m) (2*m*m) a = true := by
  have k : 2 ≤ r := e.symm ▸ Nat.pow_le_pow_right (by decide : 0<2) v
  let t := y+4-4*r
  have d : t+4*r=y+4 := by unfold t;omega
  have j : y ≤ 2*m := by nlinarith only [l,k]
  refine toll_fit (x:=2*r+1) (t:=t) (y:=y) p v (by omega) f
    (by omega) (by omega) (by rwa [← e]) ?_ ?_
  · linarith only [u,q,d,congrArg (fun x => x*r) d]
  linarith only [u,w,d,congrArg (fun x => x*r) d,congrArg (fun x => x*m) d]

end FormalResearch.Discrete.Paths.Fan
