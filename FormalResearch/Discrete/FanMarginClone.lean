import FormalResearch.Discrete.FanMarginRational

/-!
# Uniform square matrices with matching margins

The two coarse relations lift through the same maps to the same
finite alphabet with the same uniform law on both parts.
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


theorem clone_six {P q τ u : ℚ}
    (g : MarginRoom P (universalShare P q) τ) (s : SlotRoom ((P:ℝ)*q) u) :
    ∀ j, RationalLaw (sides (earlySix g) (lateSix s) j) := by
  let a := (P-P*q)/(1-P*q)
  have e : (a:ℝ) = universalShare P q := by unfold a universalShare; push_cast; rfl
  intro j i
  fin_cases j
  · change ∃ t : ℚ, (t:ℝ) = (lateSix s).p i
    fin_cases i
    · exact ⟨P*q-2*u,by push_cast; rfl⟩
    · exact ⟨u,rfl⟩
    · exact ⟨u,rfl⟩
    · exact ⟨u,rfl⟩
    · exact ⟨u,rfl⟩
    · exact ⟨1-P*q-2*u,by push_cast; rfl⟩
  change ∃ t : ℚ, (t:ℝ) = (earlySix g).p i
  fin_cases i
  · exact ⟨a,e⟩
  · exact ⟨P,rfl⟩
  · exact ⟨τ,rfl⟩
  · exact ⟨τ,rfl⟩
  · exact ⟨(1-a-P-2*τ)/2,by push_cast;rw [e]; rfl⟩
  · exact ⟨(1-a-P-2*τ)/2,by push_cast;rw [e]; rfl⟩

def SeparatedMargins (D : Pattern 2 I E) (p : Fin 2 → Law V) (P : ℝ)
    (R R' : (Fin 2 → V) → Prop) :=
  Paths.density p R = P ∧ Paths.density p R' = P ∧ rowMass p R = rowMass p R' ∧
    columnMass p R = columnMass p R' ∧ ∃ C, Atomic D p R' C ∧ ¬Atomic D p R C

theorem clone_tests {R' : (Fin 2 → V) → Prop} (hp : 0 < P) (h : SeparatedMargins D p P R R')
    (w : Fin 2 → Law X) (f : Fin 2 → X → V) (e : (fun j => (w j).map (f j)) = p) :
    SeparatedMargins D w P (fun z => R (act f z)) (fun z => R' (act f z)) := by
  subst p
  obtain ⟨k,l,m,n,C,u,v⟩ := h
  refine ⟨(coarse_density w f R).trans k,(coarse_density w f R').trans l,?_,?_,
    C,(clone_iff w f R' (hp.trans_eq l.symm)).mpr u,fun t => v (coarse_atomic w f R t)⟩
  · funext i; rw [cloned_row,cloned_row,m]
  · funext i; rw [cloned_column,cloned_column,n]

theorem uniform_test_gap {P : ℚ} (h : DisjointStars D) (hi : 2 ≤ (children D i).card)
    (hp : 0 < (P:ℝ)) (pl : (P:ℝ) < 1) (f : ¬FullMixed (children D i).card P) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (R S : (Fin 2 → X) → Prop),
      SeparatedMargins D (fun _ => uniform X) P R S := by
  obtain ⟨q,r⟩ := rational_room hi hp pl f
  obtain ⟨τ,g,k⟩ := rational_margin (m:=fun j => (children D j).card) hp hi r
  obtain ⟨u,s⟩ := rational_slots (mul_pos hp r.1) ((mul_lt_of_lt_one_right hp r.2.1).trans pl)
  obtain ⟨e,e',_⟩ := matched_six g s r.2.2.2.2.1
  obtain ⟨X,_,_,a,b⟩ := clone_pair (clone_six g s)
  exact ⟨X,inferInstance,inferInstance,_,_,clone_tests hp
    ⟨e,e',(equal_rows s _).1,equal_columns g _,margin_gap h hi pl r g s k⟩
    (fun _ => uniform X) a b⟩
end FormalResearch.Discrete.Paths.Fan
