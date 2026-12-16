import FormalResearch.Discrete.FanTollGrid

/-!
# A finite check after the quadratic bound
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

def tollSide (a : ℕ) :=
  match a with
  | 0 => 0
  | 1 => 12
  | 2 => 78
  | 3 => 402
  | 4 => 1826
  | a => 8*(2^a)^2+2-15*2^a

theorem toll_order (p : 1 ≤ m) (v : 1 ≤ a)
    (g : cutScan (2*m) (2*m*m) a = true) :
    8*(2^a)^2+2 ≤ 2*m+15*2^a := by
  have ne : 1 ≤ 2*m*m := Nat.one_le_iff_ne_zero.mpr (by have : 0 < m := p; positivity)
  obtain ⟨k,t,h⟩ := (cut_scan ne).mp g
  obtain ⟨x,_,q,_,_,_,w⟩ := toll_eliminate p h
  have b := (toll_floor p v).mp le_rfl
  have f : 2 ≤ 2^a := by simpa using Nat.pow_le_pow_right (by decide : 0<2) v
  have z : 2^a=2^(a-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel v]
  let r := 2^a-1
  have e : r+1=2^a := Nat.sub_add_cancel (by omega)
  rw [← e] at b
  have i := toll_round (by omega : 1 ≤ r) q b w
  rw [← e]
  rw [← e] at z
  have d : 8*r^2+r+1 ≤ 2*m+6 := by omega
  linarith only [d]

/-- To check the short exceptional range, test only the excess row
counts x<4r and m between the quadratic lower bound and the claim. -/
def tollTry (m a : ℕ) := (List.range (min (4*2^a) (m+1))).any fun x =>
  cutTry (2*m) (2*m*m) ((2*m*m-1)/(2*m)) (cutFloor (2*m) (2*m*m) a) (m+x)

theorem toll_limit (p : 1 ≤ m) (v : 1 ≤ a) (e : m+1 ≤ 4*2^a*(2^a-1))
    (g : cutScan (2*m) (2*m*m) a = true) : tollTry m a = true := by
  have ne : 1 ≤ 2*m*m := Nat.one_le_iff_ne_zero.mpr (by have : 0 < m := p; positivity)
  obtain ⟨k,t,h⟩ := (cut_scan ne).mp g
  have b := (toll_floor p v).mp le_rfl
  obtain ⟨x,z,f,d,_,_,w⟩ := toll_eliminate p h
  have r : 2 ≤ 2^a := by simpa using Nat.pow_le_pow_right (by decide : 0<2) v
  have l : ∀ u : ℕ, 1 ≤ u →
      2*m*(u^2+m) ≤ cutFloor (2*m) (2*m*m) a*((u^2+m)+u*(m+1)) → u < 4*2^a := by
    intro u q t
    have g' := Nat.mul_le_mul_left (2^a) t
    have j := Nat.mul_lt_mul_of_pos_right b
      (show 0 < (u^2+m)+u*(m+1) by have : 0 < u := q;positivity)
    have a' : (2^a-1)*(u^2+m)<u*(m+1) := by
      apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2*m))
      linarith only [g',j,congrArg (fun w => 2*m*w*(u^2+m))
        (show 2^a-1+1=2^a by omega)]
    by_contra! bad
    have d := e.trans (Nat.mul_le_mul_right (2^a-1) bad)
    linarith only [a',Nat.mul_le_mul_left u d,Nat.zero_le ((2^a-1)*m)]
  rw [tollTry,List.any_eq_true]
  refine ⟨x,List.mem_range.mpr (lt_min (l x f w) (Nat.lt_succ_of_le d)),?_⟩
  rw [← z]
  have t' : 2*m*((2*m*m-1)/(2*m)) < 2*m*m := by
    rw [mul_comm]
    exact lt_of_le_of_lt (Nat.div_mul_le_self _ _) (by omega)
  exact (cut_try t' h.left).mpr ⟨t,h⟩

end FormalResearch.Discrete.Paths.Fan
