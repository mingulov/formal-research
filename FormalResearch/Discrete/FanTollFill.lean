import FormalResearch.Discrete.FanTollScreen

/-!
# The first successful cut at exact half area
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

theorem toll_fit (p : 1 ≤ m) (v : 1 ≤ a) (q : 1 ≤ x) (b : x ≤ m)
    (l : 1 ≤ t) (d : t ≤ 2*m) (g : y*2^a < 2*m)
    (c : 2*m ≤ (x+1)*t) (w : 2*m*x+m*t ≤ (m+x)*y+x*t) :
    cutScan (2*m) (2*m*m) a = true := by
  have ne : 1 ≤ 2*m*m := Nat.one_le_iff_ne_zero.mpr (by have : 0 < m := p; positivity)
  have i := toll_line p
  refine (cut_scan ne).mpr ⟨m+x,t,by omega,d,by omega,l,?_,?_,by omega⟩
  · have h := congrArg (fun v => v*(2*m-t)) i
    rw [add_mul,one_mul] at h
    have z : (2*m-t)+t=2*m := Nat.sub_add_cancel d
    rw [mul_comm (2*m-t)]
    linarith only [h,c,z,congrArg (fun v => m*v) z]
  have h := (toll_floor p v).mpr g
  have e : (2*m-(m+x))+(m+x) = 2*m := Nat.sub_add_cancel (by omega)
  have z : (2*m-t)+t=2*m := Nat.sub_add_cancel d
  linarith only [Nat.mul_le_mul_left (m+x) h,w,congrArg (fun v => v*(2*m-t)) e,
    congrArg (fun v => m*v) z,congrArg (fun v => x*v) z]

theorem toll_band (v : 5 ≤ a)
    (l : 8*(2^a)^2+2 ≤ 2*m+15*2^a)
    (u : 2*m+14*2^a+22 ≤ 8*(2^a)^2) :
    cutScan (2*m) (2*m*m) a = true := by
  let r := 2^a
  change 8*r^2+2 ≤ 2*m+15*r at l
  change 2*m+14*r+22 ≤ 8*r^2 at u
  have p : 32 ≤ r := Nat.pow_le_pow_right (by decide : 0 < 2) v
  have b : 2*r+1 ≤ m := by linarith only [p,l,Nat.mul_le_mul_left r p]
  let t := 4*r-11
  let y := 8*r-15
  have s : t+11=4*r := by unfold t;omega
  have d : y+15=8*r := by unfold y;omega
  refine toll_fit (x:=2*r+1) (t:=t) (y:=y) (by omega) (by omega) (by omega) b
    (by omega) (by omega) ?_ ?_ ?_
  · change y*r < _
    linarith only [l,congrArg (fun v => v*r) d]
  · linarith only [u,s,congrArg (fun v => v*r) s]
  linarith only [u,s,d,congrArg (fun v => v*r) d,congrArg (fun v => v*m) d,
    congrArg (fun v => v*r) s,congrArg (fun v => v*m) s,p]

theorem toll_fit_large (v : 5 ≤ a) (h : r = 2^a)
    (j : 2*m+15*r = 8*r^2+2) : cutScan (2*m) (2*m*m) a = true := by
  subst r
  have p : 32 ≤ 2^a := Nat.pow_le_pow_right (by decide : 0<2) v
  exact toll_band v j.ge (by omega)

end FormalResearch.Discrete.Paths.Fan
