import FormalResearch.Discrete.FanTestBill

/-!
# A strict obstruction from one missed word

The empty-pin budget balances exactly. One common word
with positive prior and no eligible row except a small one
therefore rules out any unit solution.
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


variable {F₀ : V → Prop} {G₀ : V → V → Prop} {v₁ v₂ : V} {α₁ β₁ : Law V} {w₁ : I → V}


theorem strict_word_cost (hp : 0 < P) (n : 0 < L) (v : a < P)
    (u : P^d*x ≤ b^d-L) (w : P^(d+1)*y ≤ a*L) :
    P*x+P*y < P*(b/P)^d := by
  rw [div_pow,← mul_div_assoc,lt_div_iff₀ (pow_pos hp _)]
  rw [pow_succ] at w
  linarith only [mul_le_mul_of_nonneg_left u hp.le,w,mul_lt_mul_of_pos_right v n]

theorem missed_word (r : Rectangle D {i} J) (hp : 0 < P) (e : Paths.density p R = P)
    (E : V → Prop) (F : V → Prop) (v : V) (x : I → V)
    (s : (p 1).p v < P) (l : 0 < leafPrior (p 0) J x) (t : acceptsPin F J x)
    (b : outsideBill (p 1) (p 0) (fun u y => hit R y u) F E P J.card +
      P*((p 0).mass F / P)^J.card ≤ P)
    (g : ∀ u, ¬E u → (∀ j ∈ J, hit R (x j) u) → u = v) :
    ¬Atomic D p R 1 := by
  rintro ⟨ν,h,w⟩
  let G (u y : V) := hit R y u
  have z := billed_sum r hp e w G F E
  obtain ⟨z₁,z₂⟩ := off_costs r e w v x t
  have m := strict_word_cost hp l s z₁ z₂
  have y := three_events ν (fun z => ∃ u, billed G F E i J u z)
    (fun z => offWord F J x (z 0)) (fun z => z 1 i = v ∧ onSet J x (z 0)) (by
      intro z u
      have j (k) (c : k ∈ J) : G (z 1 i) (z 0 k) :=
        repeated_valid (A:=D) (U:={i}) (J:=J) (fun j hj => by rw [r.2.2,if_pos hj])
          R z (h z u) k c i (mem_singleton_self _)
      by_cases q : E (z 1 i)
      · exact Or.inl ⟨z 1 i,by simp [billed,q]⟩
      by_cases k : acceptsPin F J (z 0)
      · by_cases d : onSet J x (z 0)
        · exact Or.inr (Or.inr ⟨g _ q (fun a l => by rw [← d a l]; exact j a l),d⟩)
        exact Or.inr (Or.inl ⟨k,d⟩)
      exact Or.inl ⟨z 1 i,by rw [billed,if_neg q]; exact ⟨rfl,j,k⟩⟩)
  have c := mul_le_mul_of_nonneg_left y hp.le
  unfold G at z c
  linarith only [z,b,m,c]
end FormalResearch.Discrete.Paths.Fan
