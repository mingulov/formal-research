import FormalResearch.Discrete.FanPadPrice

/-!
# Moving the sensitivity lower bound to every feasible size

The core is any admissible multiple. Its challenge score is
the exact price on the larger matrix, not a rounded target.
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

variable {H₁ H₂ : (Fin 2 → X) → Prop} {M : Finset ((X ⊕ Y) × (X ⊕ Y))}


def SwitchWitness (d n k : ℕ) (P c : ℝ) :=
  ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (R S : (Fin 2 → X) → Prop),
    let p := uniformPair X
    Fintype.card X = n ∧ SwitchBudget k R S ∧ ActiveLetters p R ∧
      Paths.density p R = P ∧ c*k/(n:ℝ)^2 ≤ logTariff d p R - logTariff d p S

def Responsive (X : Type) [Fintype X] [Nonempty X] (d n k : ℕ) (P c : ℝ) :=
  let p := uniformPair X
  ∀ F : ((Fin 2 → X) → Prop) → ℝ,
      (∀ R, Paths.density p R = P → |F R - logTariff d p R| ≤ c) →
      ∃ R S, SwitchBudget k R S ∧ ActiveLetters p R ∧ Paths.density p R = P ∧
        c*k/(n:ℝ)^2 ≤ F R - F S

theorem pad_transfer [Nonempty X] (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1)
    (b : FeasibleCount n P) (m : Fintype.card (X ⊕ Y) = n)
    (l : 1 ≤ P * n) (z : editRate d P * (2*((Fintype.card Y:ℝ) / n)) ≤ c)
    (t : 0 ≤ c) (h : Responsive X d n k P c) :
    SwitchWitness d n k P c := by
  obtain ⟨R,_,_,_,e,_⟩ := h (logTariff d (uniformPair X)) (fun _ _ => by simpa using t)
  obtain ⟨M,g⟩ := frame_exists hp pl (count_feasible e) (Y:=Y) (by rwa [m]) (by rwa [m])
  obtain ⟨A,B,w,u,v,j⟩ := h (fun R => logTariff d (uniformPair (X ⊕ Y)) (framed M R)) (by
    intro Q q
    exact (framed_tariff hd hp pl g q).trans (by rwa [m]))
  exact ⟨X ⊕ Y,inferInstance,inferInstance,_,_,m,framed_switches M w,framed_active g u,
    framed_density g v,j⟩
end FormalResearch.Discrete.Paths.Fan
