import FormalResearch.Discrete.FanFlipRows

/-!
# The three-cylinder obstruction persists

The balancing row is still covered by common leaf pins.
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


theorem flip_offer (r : Rectangle D {i} J) (g : FlipRoom P (P*q) a τ u) (s : SlotRoom (P*q) u)
    (w : Atomic D (sides (exactSix g) (lateSix s)) (predicateSix (trimSix blockSix)) C) :
    1 ≤ C * blockOffer J.card P q a τ u := by
  obtain ⟨ν,h,z⟩ := w
  have e := (flip_density g s).1
  obtain ⟨m,n,l⟩ := three_costs r e z 0 2 otherSix commonSix
  have v := three_events ν (fun x => x 1 i = 0) (fun x => acceptsPin commonSix J (x 0))
    (fun x => x 1 i = 2 ∧ escapes J otherSix commonSix (x 0)) (by
      intro x hx
      by_cases a : x 1 i = 0
      · exact Or.inl a
      right
      by_cases b : acceptsPin commonSix J (x 0)
      · exact Or.inl b
      have t (j) (hj : j ∈ J) : trimSix blockSix (x 1 i) (x 0 j) :=
        repeated_valid (A:=D) (U:={i}) (J:=J) (fun j hj => by rw [r.2.2,if_pos hj])
          (predicateSix (trimSix blockSix)) x (h x hx) j hj i (mem_singleton_self _)
      have h' (j) (hj : j ∈ J) : blockSix (x 1 i) (x 0 j) := by
        by_cases f : x 1 i = 5
        · have u : x 0 j = 1 := by simpa [trimSix,f] using t j hj
          simp [f,u,blockSix,commonSix]
        simpa [trimSix,f] using t j hj
      by_cases y : x 1 i = 2
      · exact Or.inr ⟨y,fun j hj => by simpa [blockSix,a,y] using h' j hj,b⟩
      exact Or.inl (fun j hj => by simpa [blockSix,a,y] using h' j hj))
  obtain ⟨f,t,_,_,o,_⟩ := late_six_degrees s
  have hp := g.1.1
  have m' := (le_div_iff₀ hp).mpr (by rw [mul_comm]; exact m :
    ν.mass (fun x => x 1 i = 0)*P ≤ C*a)
  have n' := (le_div_iff₀ (pow_pos hp J.card)).mpr (by rw [mul_comm,← f]; exact n :
    ν.mass (fun x => acceptsPin commonSix J (x 0))*P^J.card ≤ C*(P*q)^J.card)
  have l' := (le_div_iff₀ (pow_pos hp (J.card+1))).mpr (by
    rw [mul_comm,← o]
    conv_rhs => rhs; rhs; lhs; rw [← t]
    exact l : ν.mass (fun x => x 1 i = 2 ∧ escapes J otherSix commonSix (x 0))*P^(J.card+1) ≤
      C*(τ*((P*q)^J.card-(P*q-2*u)^J.card)))
  refine (v.trans (add_le_add (add_le_add m' n') l')).trans_eq ?_
  rw [blockOffer,div_pow,mul_pow,pow_succ]
  field_simp

theorem flip_no_unit (r : Rectangle D {i} J) (hd : 2 ≤ J.card)
    (g : FlipRoom P (P*q) (exactHigh J.card P q τ u) τ u) (s : SlotRoom (P*q) u) :
    ¬Atomic D (sides (exactSix g) (lateSix s)) (predicateSix (trimSix blockSix)) 1 := by
  intro t
  have n := flip_offer r g s t
  have j := offer_gap hd g.1 s
  rw [spread_exact _ g.1.1] at j
  rw [one_mul] at n
  exact j.not_ge n
end FormalResearch.Discrete.Paths.Fan
