import FormalResearch.Discrete.FanMarginCover

/-!
# An upper bound on the aligned retention

Count special-row words only when the common event has not
already paid for them. This is stronger than paying the whole row.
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


theorem three_events {X : Type} [Fintype X] (w : Law X) (A B H : X → Prop)
    (h : ∀ x, 0 < w.p x → A x ∨ B x ∨ H x) :
    1 ≤ w.mass A + w.mass B + w.mass H := by
  rw [Law.mass,Law.mass,Law.mass,← Law.av_add,← Law.av_add]
  conv_lhs => rw [← w.av_const 1]
  apply av_support_le
  intro x hx
  rcases h x hx with u|u|u <;> rw [if_pos u] <;> split_ifs <;> norm_num

def blockOffer (d : ℕ) (P q a τ u : ℝ) :=
  a/P + q^d + τ/P*(q^d-((P*q-2*u)/P)^d)

theorem aligned_offer (r : Rectangle D {i} J) (g : MarginRoom P a τ) (s : SlotRoom (P*q) u)
    (k : a+(1-a)*(P*q) = P)
    (w : Atomic D (sides (earlySix g) (lateSix s)) (predicateSix blockSix) C) :
    1 ≤ C * blockOffer J.card P q a τ u := by
  obtain ⟨ν,h,z⟩ := w
  have e := (matched_six g s k).1
  obtain ⟨m,n,l⟩ := three_costs r e z 0 2 otherSix commonSix
  have v := three_events ν (fun x => x 1 i = 0) (fun x => acceptsPin commonSix J (x 0))
    (fun x => x 1 i = 2 ∧ escapes J otherSix commonSix (x 0)) (by
      intro x hx
      by_cases a : x 1 i = 0
      · exact Or.inl a
      right
      by_cases b : acceptsPin commonSix J (x 0)
      · exact Or.inl b
      have t (j) (hj : j ∈ J) : blockSix (x 1 i) (x 0 j) :=
        repeated_valid (A:=D) (U:={i}) (J:=J) (fun j hj => by rw [r.2.2,if_pos hj])
          (predicateSix blockSix) x (h x hx) j hj i (mem_singleton_self _)
      by_cases y : x 1 i = 2
      · exact Or.inr ⟨y,fun j hj => by simpa [blockSix,a,y] using t j hj,b⟩
      exact Or.inl (fun j hj => by simpa [blockSix,a,y] using t j hj))
  obtain ⟨f,t,_,_,o,_⟩ := late_six_degrees s
  have hp := g.1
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
end FormalResearch.Discrete.Paths.Fan
