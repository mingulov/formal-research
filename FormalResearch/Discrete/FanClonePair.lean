import FormalResearch.Discrete.FanCloneUniform

/-!
# A common uniform alphabet for the two margins

Project the uniform lift of the product distribution to its two
coordinates. Pulling back a relation then replicates both indexed
degree vectors, not merely their multisets.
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


theorem clone_pair (h : ∀ j, RationalLaw (p j)) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (f : Fin 2 → X → V),
      (fun j => (uniform X).map (f j)) = p := by
  have t : RationalLaw ((p 1).independent (p 0)) := by
    rintro ⟨i,j⟩
    obtain ⟨a,u⟩ := h 1 i
    obtain ⟨b,v⟩ := h 0 j
    exact ⟨a*b,by rw [Rat.cast_mul,u,v]; rfl⟩
  obtain ⟨X,_,_,f,e⟩ := rational_uniform t
  let k := sides (fun x => (f x).1) (fun x => (f x).2)
  refine ⟨X,inferInstance,inferInstance,k,?_⟩
  funext j
  apply same_law
  intro i
  have z (g : V × V → V) : ((uniform X).map (fun x => g (f x))).p i =
      ((p 1).independent (p 0)).mass (fun v => g v = i) := by
    rw [← Law.mass_single,Law.mass_map,← e,Law.mass_map]
  fin_cases j
  · refine (z Prod.snd).trans ?_
    rw [Law.mass,Law.independent_av]
    change (p 1).av (fun _ => (p 0).mass (fun y => y=i)) = (p 0).p i
    rw [Law.av_const,Law.mass_single]
  refine (z Prod.fst).trans ?_
  rw [Law.mass,Law.independent_av]
  change (p 1).av (fun x => (p 0).av (fun _ => if x=i then 1 else 0)) = (p 1).p i
  simp only [Law.av_const]
  exact (p 1).mass_single i

theorem cloned_row (q : Fin 2 → Law X) (f : Fin 2 → X → V)
    (R : (Fin 2 → V) → Prop) (i : X) :
    rowMass q (fun z => R (act f z)) i =
      rowMass (fun j => (q j).map (f j)) R (f 1 i) := by
  rw [rowMass,rowMass,Law.mass_map]
  have e (y : X) : act f (sides i y) = sides (f 1 i) (f 0 y) := by
    funext j; fin_cases j <;> rfl
  simp only [hit,e]

theorem cloned_column (q : Fin 2 → Law X) (f : Fin 2 → X → V)
    (R : (Fin 2 → V) → Prop) (i : X) :
    columnMass q (fun z => R (act f z)) i =
      columnMass (fun j => (q j).map (f j)) R (f 0 i) := by
  rw [columnMass,columnMass,Law.mass_map]
  have e (y : X) : act f (sides y i) = sides (f 1 y) (f 0 i) := by
    funext j; fin_cases j <;> rfl
  simp only [hit,e]
end FormalResearch.Discrete.Paths.Fan
