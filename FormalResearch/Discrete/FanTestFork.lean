import FormalResearch.Discrete.FanTestObstruction

/-!
# One missing fork and the parity table

On the negative side the sole ordinary row is too small
to pay for a particular mixed pair of hidden-sign columns.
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


theorem missed_pair (hp : 0 < P) (e : Paths.density p R = P)
    (E : V → Prop) (F : V → Prop) (v y z : V)
    (s : (p 1).p v < P) (l : 0 < (p 0).p y) (l' : 0 < (p 0).p z) (t : F y) (t' : F z)
    (b : outsideBill (p 1) (p 0) (fun u y => hit R y u) F E P 2 +
      P*((p 0).mass F / P)^2 ≤ P)
    (g : ∀ u, ¬E u → hit R y u → hit R z u → u = v) :
    ¬Atomic (starCopies 1 2) p R 1 := by
  let J := children (starCopies 1 2) (.inl 0)
  have j : J.card = 2 := copies_active _ _
  obtain ⟨i,k,d,f⟩ := card_eq_two.mp j
  let x := fun a => if a=i then y else z
  apply missed_word (one_copy (by decide : 0 < 2)) hp e E F v x s
  · change 0 < leafPrior _ J _
    rw [leafPrior,f,prod_pair d]
    simpa [x,d.symm] using mul_pos l l'
  · change acceptsPin F J x
    simp [acceptsPin,f,x,d.symm,t,t']
  · simpa only [copies_active] using b
  intro u w a
  change ∀ t ∈ J, hit R (x t) u at a
  rw [f] at a
  exact g u w (by simpa [x] using a i (by simp)) (by simpa [x,d.symm] using a k (by simp))

theorem negative_fork {a b : I} (h : a ≠ b) (e : Even (Fintype.card I))
    {α β : Law (TestLetter I)} (hp : 0 < P)
    (y : Paths.density (sides α β) (parityRule a b 0) = P)
    (j : α.p (.inl 1) < P)
    (n : 0 < β.p (.inr (a,zeroTag I))) (n' : 0 < β.p (.inr (b,oneTag e)))
    (k : outsideBill α β (twoTable a b 0) (inCommon a b) (exemptType a b) P 2 +
      P*(β.mass (inCommon a b)/P)^2 ≤ P) :
    ¬Atomic (starCopies 1 2) (sides α β) (parityRule a b 0) 1 :=
  missed_pair hp y (exemptType a b) (inCommon a b) (.inl 1)
    (.inr (a,zeroTag I)) (.inr (b,oneTag e)) j n n'
    (Or.inl rfl) (Or.inr rfl) k (fun _ z u v => blocked_pair h e z u v)
end FormalResearch.Discrete.Paths.Fan
