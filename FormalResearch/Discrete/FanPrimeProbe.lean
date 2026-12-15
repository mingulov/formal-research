import FormalResearch.Discrete.FanPrimeBinary

/-!
# A complementary pair of probes

A split low row and its high complement switch between two
small blocks. The weights on each side clear at width 96.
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



def ratioRows : Law (Fin 4) :=
  ⟨fun i => if i=0 then 75/96 else if i=2 then 3/96 else 9/96,fun i => by fin_cases i <;> norm_num +decide,
    by norm_num +decide [Fin.sum_univ_four]⟩

def ratioColumns : Law (Fin 4) :=
  ⟨fun i => if i=0 ∨ i=1 then 1/12 else 5/12,fun i => by fin_cases i <;> norm_num +decide,
    by norm_num +decide [Fin.sum_univ_four]⟩

def ratioLaws := sides ratioRows ratioColumns

def ratioHit (δ : Bool) (i y : Fin 4) :=
  if i=0 then y=0 else if i=1 then y=(if δ then 1 else 0)
  else if i=2 then y≠0 else y≠(if δ then 1 else 0)

def ratioRule (δ : Bool) (z : Fin 2 → Fin 4) := ratioHit δ (z 1) (z 0)

theorem ratio_rows (δ : Bool) (i : Fin 4) :
    rowMass ratioLaws (ratioRule δ) i = (if i=0 ∨ i=1 then 1/12 else 11/12) := by
  change ratioColumns.mass (ratioHit δ i) = _
  cases δ <;> fin_cases i <;>
    norm_num +decide [ratioColumns,Law.mass,Law.av,Fin.sum_univ_four,ratioHit]

theorem ratio_columns (i : Fin 4) :
    columnMass ratioLaws (ratioRule false) i = columnMass ratioLaws (ratioRule true) i := by
  change ratioRows.mass (fun j => ratioHit false j i) =
    ratioRows.mass (fun j => ratioHit true j i)
  fin_cases i <;> norm_num +decide [ratioRows,Law.mass,Law.av,Fin.sum_univ_four,ratioHit]

theorem ratio_density (δ : Bool) : Paths.density ratioLaws (ratioRule δ) = 3/16 := by
  rw [← row_mean]
  change ratioRows.av (rowMass ratioLaws (ratioRule δ)) = _
  norm_num +decide [ratioRows,Law.av,Fin.sum_univ_four,ratio_rows]

theorem ratio_mesh : ∀ j i, TestGrid 96 ((ratioLaws j).p i) := by
  intro j i
  fin_cases j <;> fin_cases i
  · exact ⟨8,by norm_num +decide [ratioLaws,sides,ratioColumns]⟩
  · exact ⟨8,by norm_num +decide [ratioLaws,sides,ratioColumns]⟩
  · exact ⟨40,by norm_num +decide [ratioLaws,sides,ratioColumns]⟩
  · exact ⟨40,by norm_num +decide [ratioLaws,sides,ratioColumns]⟩
  · exact ⟨75,by norm_num +decide [ratioLaws,sides,ratioRows]⟩
  · exact ⟨9,by norm_num +decide [ratioLaws,sides,ratioRows]⟩
  · exact ⟨3,by norm_num +decide [ratioLaws,sides,ratioRows]⟩
  · exact ⟨9,by norm_num +decide [ratioLaws,sides,ratioRows]⟩
end FormalResearch.Discrete.Paths.Fan
