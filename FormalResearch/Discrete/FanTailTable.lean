import FormalResearch.Discrete.FanTailParameters

/-!
# A single table witnesses the whole upper envelope

Uniformly clone the binary OR instance by a singled-out row
and the complement of a singled-out column.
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



def oneHole (v : V) (z : Fin 2 → V) := z 1 = v ∨ z 0 ≠ v

def holeMap (v : V) := sides (fun i => decide (i=v)) (fun j => decide (j≠v))

omit [Fintype V] in
theorem hole_rule (v : V) : oneHole v = fun z => binary (act (holeMap v) z) := by
  funext z
  change (z 1 = v ∨ z 0 ≠ v) = (decide (z 1=v) = true ∨ decide (z 0≠v) = true)
  simp

theorem hole_laws [Nonempty V] (v : V) (h : 1 < (Fintype.card V:ℝ)) :
    let n := (Fintype.card V:ℝ)
    let w := uniform V
    let a := w.map (holeMap v 1)
    let b := w.map (holeMap v 0)
    (fun j => w.map (holeMap v j)) = sides a b ∧
    a.p true = universalShare (widthP n) (widthQ n) ∧
    b.p true = widthP n * widthQ n ∧
    Paths.density (sides a b) binary = widthP n := by
  intro n w a b
  have t : a.p true = universalShare (widthP n) (widthQ n) := by
    rw [(width_parameters h).2.1,← Law.mass_single,Law.mass_map]
    change w.mass (fun i => decide (i=v) = true) = _
    simp only [decide_eq_true_eq,Law.mass_single]
    exact (one_div n).symm
  have u : b.p true = widthP n * widthQ n := by
    rw [(width_parameters h).2.2,← Law.mass_single,Law.mass_map]
    change w.mass (fun i => decide (i≠v) = true) = _
    simp only [decide_eq_true_eq,ne_eq,mass_compl,Law.mass_single]
    rw [one_div]
    rfl
  have q := width_range h.le
  obtain ⟨i,j,k,_⟩ := width_pp h
  refine ⟨?_,t,u,bool_density t u (share_spec (i.trans j) k q.1 q.2.1.le).2.2⟩
  funext j
  fin_cases j <;> rfl

theorem hole_density [Nonempty V] (v : V) (h : 1 < (Fintype.card V:ℝ)) :
    Paths.density (uniformPair V) (oneHole v) = widthP (Fintype.card V) := by
  obtain ⟨t,_,_,e⟩ := hole_laws v h
  rw [hole_rule,coarse_density]
  exact (congrArg (fun p => Paths.density p binary) t).trans e

theorem hole_price [Nonempty V] (v : V) (h : 1 < (Fintype.card V:ℝ)) (hd : 2 ≤ d) :
    pointPrice (starCopies 1 d) (uniformPair V) (oneHole v) =
      widthTop (Fintype.card V) / widthBound (Fintype.card V) d := by
  obtain ⟨t,a,b,e⟩ := hole_laws v h
  obtain ⟨i,j,k,_⟩ := width_pp h
  have q := width_range h.le
  have r : 0 < Paths.density (fun j => (uniformPair V j).map (holeMap v j)) binary :=
    (i.trans j).trans_eq ((congrArg (fun p => Paths.density p binary) t).trans e).symm
  have g : pointPrice (starCopies 1 d) (uniformPair V) (oneHole v) =
      (forestValue (starCopies 1 d) (widthP (Fintype.card V)) (widthQ (Fintype.card V)))⁻¹ := by
    apply pointPrice_eq
    intro C
    rw [hole_rule,clone_iff _ _ _ r]
    unfold uniformPair
    rw [t]
    exact forest_binary_iff (copies_forest _ _) (i.trans j) k ⟨q.1,q.2.1.le⟩ a b e
  rw [g,forestValue,Fintype.prod_sum_type]
  have z : orValue 0 (widthP (Fintype.card V)) (widthQ (Fintype.card V)) = 1 := by simp [orValue]
  simp only [copies_active,copies_dummy,card_empty,z,prod_const_one,mul_one,
    prod_const,card_univ,Fintype.card_fin,pow_one,width_value h hd,inv_div]
end FormalResearch.Discrete.Paths.Fan
