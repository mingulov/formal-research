import FormalResearch.Discrete.FanShapeDegree

/-!
# Two instances preserving both weighted margins

Move two small rows from aligned alternatives to crossed alternatives.
The row masses, column masses and both full-support priors stay fixed.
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


def sixWeights (a b c f g h : ℝ) : Fin 6 → ℝ := ![a,b,c,f,g,h]

theorem six_total (a b c f g h : ℝ) : ∑ j, sixWeights a b c f g h j = a+b+c+f+g+h := by
  rw [Fin.sum_univ_six]; rfl

theorem six_pos {f g h : ℝ} (an : 0 < a) (bn : 0 < b) (cn : 0 < c)
    (fn : 0 < f) (gn : 0 < g) (hn : 0 < h) (i : Fin 6) : 0 < sixWeights a b c f g h i := by
  fin_cases i <;> simp [sixWeights,an,bn,cn,fn,gn,hn]

def MarginRoom (P a τ : ℝ) := 0 < P ∧ 0 < a ∧ 0 < τ ∧ 2*τ < 1-a-P

def SlotRoom (b u : ℝ) := 0 < u ∧ 2*u < b ∧ 2*u < 1-b

def earlySix (g : MarginRoom P a τ) : Law (Fin 6) :=
  let v := (1-a-P-2*τ)/2
  have n : 0 < v := half_pos (sub_pos.mpr g.2.2.2)
  ⟨sixWeights a P τ τ v v,fun i => (six_pos g.2.1 g.1 g.2.2.1 g.2.2.1 n n i).le,
    by rw [six_total]; unfold v; ring⟩

def lateSix (s : SlotRoom b u) : Law (Fin 6) :=
  ⟨sixWeights (b-2*u) u u u u (1-b-2*u),
    fun i => (six_pos (sub_pos.mpr s.2.1) s.1 s.1 s.1 s.1 (sub_pos.mpr s.2.2) i).le,
    by rw [six_total]; ring⟩

theorem margin_support (g : MarginRoom P a τ) (s : SlotRoom b u) (j : Fin 2) (i : Fin 6) :
    0 < (sides (earlySix g) (lateSix s) j).p i := by
  have n := half_pos (sub_pos.mpr g.2.2.2)
  fin_cases j
  · exact six_pos (sub_pos.mpr s.2.1) s.1 s.1 s.1 s.1 (sub_pos.mpr s.2.2) i
  · exact six_pos g.2.1 g.1 g.2.2.1 g.2.2.1 n n i

def commonSix (j : Fin 6) := j=0 ∨ j=1 ∨ j=2
def otherSix (j : Fin 6) := j=0 ∨ j=3 ∨ j=4
def firstSix (j : Fin 6) := j=0 ∨ j=3 ∨ j=2
def lastSix (j : Fin 6) := j=0 ∨ j=1 ∨ j=4

def blockSix (i : Fin 6) : Fin 6 → Prop :=
  if i=0 then (fun _ => True) else if i=2 then otherSix else commonSix

def spreadSix (i : Fin 6) : Fin 6 → Prop :=
  if i=0 then (fun _ => True) else if i=2 then firstSix else if i=3 then lastSix else commonSix

def predicateSix (G : Fin 6 → Fin 6 → Prop) (z : Fin 2 → Fin 6) := G (z 1) (z 0)

def columnMass (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (j : V) :=
  (p 1).mass fun i => hit R j i
end FormalResearch.Discrete.Paths.Fan
