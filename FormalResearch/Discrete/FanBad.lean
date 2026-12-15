import FormalResearch.Discrete.FanRemote

/-!
# The mass of a thin common neighborhood

Averaging a conditioned tuple over its anchor returns the mass of
its common neighborhood. This identity includes zero-mass columns.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

theorem restricted_atom (p : Law V) (G : V → Prop) (x : V) :
    p.mass G * (restrictLaw p G).p x = if G x then p.p x else 0 := by
  by_cases h : 0 < p.mass G
  · unfold restrictLaw tilt
    unfold Law.mass at *
    rw [dif_pos h]
    dsimp only
    rw [mul_div_cancel₀ _ h.ne']
    by_cases g : G x <;> simp [g]
  · have z := le_antisymm (not_lt.mp h) (p.mass_nonneg _)
    rw [z,zero_mul]
    split
    · rename_i g
      exact (p.nn x).antisymm (le_trans ((p.mass_single x).symm.trans_le
        (p.mass_le (A:=fun u => u = x) (B:=G) (by rintro _ rfl; exact g))) z.le)
    · rfl

theorem restricted_tuple (p : Law V) (G : V → Prop) (H : (Fin k → V) → Prop) :
    p.mass G ^ k * (block (fun _ : Fin k => restrictLaw p G)).mass H =
      (block (fun _ : Fin k => p)).mass (fun x => H x ∧ ∀ i, G (x i)) := by
  have e (x : Fin k → V) : p.mass G ^ k * (block (fun _ : Fin k => restrictLaw p G)).p x =
      if ∀ i, G (x i) then (block (fun _ : Fin k => p)).p x else 0 := by
    have m : p.mass G ^ k = ∏ _i : Fin k, p.mass G := by simp
    rw [m]
    simp only [block,← prod_mul_distrib,restricted_atom,Fintype.prod_ite_zero]
    split <;> simp_all only
  conv_lhs => rhs; rw [Law.mass,Law.av]
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [← mul_assoc,e]
  by_cases a : H x <;> by_cases b : ∀ i, G (x i) <;> simp [a,b]

def hit (R : (Fin 2 → V) → Prop) (y x : V) := R (sides x y)

def weak (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (ε : ℝ)
    (k : ℕ) (x : Fin k → V) :=
  (p 0).mass (fun y => ∀ i, hit R y (x i)) < ε*Paths.density p R ^ k

def selected (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (y : V) :=
  restrictLaw (p 1) (hit R y)

def risk (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (ε : ℝ) (k : ℕ) (y : V) :=
  (block (fun _ : Fin k => selected p R y)).mass (weak p R ε k)

theorem risk_nn (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (ε : ℝ) (k : ℕ) (y : V) :
    0 ≤ risk p R ε k y := Law.mass_nonneg _ _

theorem mass_flip {X Y : Type} [Fintype X] [Fintype Y] (p : Law X) (q : Law Y)
    (B : X → Y → Prop) :
    p.av (fun x => q.mass (B x)) = q.av (fun y => p.mass (fun x => B x y)) :=
  Law.av_comm p q (fun x y => if B x y then 1 else 0)

theorem risk_bound (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) {ε : ℝ}
    (a : 0 ≤ ε) (k : ℕ) :
    (p 0).av (fun y => column p R y ^ k * risk p R ε k y) ≤ ε * Paths.density p R ^ k := by
  let f (y : V) (x : Fin k → V) := weak p R ε k x ∧ ∀ i, hit R y (x i)
  let q := block (fun _ : Fin k => p 1)
  have e (y : V) : column p R y ^ k * risk p R ε k y = q.mass (f y) :=
    restricted_tuple (p 1) (hit R y) (weak p R ε k)
  simp_rw [e]
  rw [mass_flip _ _ f]
  apply q.av_bound
  intro x
  by_cases h : weak p R ε k x
  · simp only [f,h,true_and]
    exact le_of_lt h
  · simp only [f,h,false_and,Law.mass,↓reduceIte,Law.av_const]
    exact mul_nonneg a (pow_nonneg (Law.mass_nonneg _ _) _)

end FormalResearch.Discrete.Paths.Fan
