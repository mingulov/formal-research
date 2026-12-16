import FormalResearch.Discrete.FanDegreeTax

/-!
# Only active degrees can move when row masses are fixed

This reduction works for arbitrary positive real density and
arbitrary priors, without uniformity or a switch path.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}

variable {D : Pattern 2 I E} {i : I} {S : Finset I} {T K : Scope 2 I}
variable {ν : Law (Assignment 2 I V)} {C W q : ℝ} {cost : I → ℝ}

variable {a b c τ u L : ℝ} {β : Law V} {H F : V → Prop}
variable {η₆ θ₆ : Law (Fin 6)} {G₆ : Fin 6 → Fin 6 → Prop}

variable {X Y : Type} [Fintype X] [Fintype Y] {r : ℕ}

variable {A : Pattern r I E} {w : Fin r → Law V} {G G' : (Fin r → V) → Prop}
variable {σ : Law (Assignment r I V)} {R' : (Fin 2 → V) → Prop}


variable {m : ℕ}


variable {I' E' : Type} [Fintype I'] [DecidableEq I'] {D' : Pattern 2 I' E'}


theorem stationary_tariff (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (f : FullMixed d P) :
    exp (logTariff d p R) = (rowValue p R P d)⁻¹ := by
  have t := star_point_price hd hp pl e 1
  rw [Nat.cast_one,one_mul] at t
  rw [← t]
  apply pointPrice_eq
  intro c
  have h := one_copy (by omega : 0 < d)
  have g := clipped_exact (C:=c) h (by rw [copies_active]; exact hd) hp pl
    (by rw [copies_active]; exact f) e
  rwa [copies_active] at g

theorem mobile_change (m : ℕ) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (e' : Paths.density p R' = P)
    (h : rowMass p R = rowMass p R') (v : ℕ → ℝ) :
    ∑ j ∈ range (m+1), v j*(degreeTax p R j - degreeTax p R' j) =
      logScore (m:=m) (P:=P) (fun i => v i.val) p R -
      logScore (m:=m) (P:=P) (fun i => v i.val) p R' := by
  let f := fun j => v j*(degreeTax p R j - degreeTax p R' j)
  have t : ∑ j ∈ mobileSet m P, f j = ∑ j ∈ range (m+1), f j := by
    refine sum_filter_of_ne ?_
    intro j _ n
    by_cases b : 2 ≤ j
    · refine ⟨b,fun y => n ?_⟩
      have z := stationary_tariff b hp pl e y
      have z' := stationary_tariff b hp pl e' y
      unfold rowValue at z z'
      rw [h] at z
      simp only [f,degreeTax,if_pos b,exp_injective (z.trans z'.symm),sub_self,mul_zero]
    exact False.elim (n (by simp [f,degreeTax,b]))
  have q : ∑ j ∈ mobileSet m P, f j = ∑ j : Mobile m P, f j.val :=
    sum_subtype _ (fun _ => Iff.rfl) _
  rw [← t,q,logScore,logScore,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by simp only [f,degreeTax,if_pos (mobile_spec j).2.1,mul_sub]
end FormalResearch.Discrete.Paths.Fan
