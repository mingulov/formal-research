import FormalResearch.Discrete.FanMarginLaws

/-!
# Equal rows and columns, unequal intersections

The four alternatives all have mass b; their overlaps with the
common set differ by one slot, each of mass u.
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


theorem late_six_degrees (s : SlotRoom b u) :
    let β := lateSix s
    β.mass commonSix = b ∧ β.mass otherSix = b ∧
    β.mass firstSix = b ∧ β.mass lastSix = b ∧
    β.mass (fun j => otherSix j ∧ commonSix j) = b-2*u ∧
    β.mass (fun j => firstSix j ∧ commonSix j) = b-u ∧
    β.mass (fun j => lastSix j ∧ commonSix j) = b-u := by
  intro β
  simp +decide [β,lateSix,Law.mass,Law.av,Fin.sum_univ_six,sixWeights,commonSix,
    otherSix,firstSix,lastSix]
  repeat' first | constructor | ring

theorem equal_columns (g : MarginRoom P a τ) (β : Law (Fin 6)) :
    columnMass (sides (earlySix g) β) (predicateSix blockSix) =
      columnMass (sides (earlySix g) β) (predicateSix spreadSix) := by
  funext y
  change (earlySix g).mass (fun i => blockSix i y) = (earlySix g).mass (fun i => spreadSix i y)
  fin_cases y <;> simp +decide [earlySix,Law.mass,Law.av,Fin.sum_univ_six,sixWeights,commonSix,
    otherSix,firstSix,lastSix,blockSix,spreadSix]

theorem equal_rows (s : SlotRoom b u) (α : Law (Fin 6)) :
    let p := sides α (lateSix s)
    rowMass p (predicateSix blockSix) = rowMass p (predicateSix spreadSix) ∧
    rowMass p (predicateSix spreadSix) = (fun j => if j=0 then 1 else b) := by
  intro p
  obtain ⟨a,c,f,l,_⟩ := late_six_degrees s
  have t : (lateSix s).mass (fun _ => True) = 1 := by simp [Law.mass,Law.av_const]
  suffices ∀ j, (lateSix s).mass (blockSix j) = (if j=0 then 1 else b) ∧
      (lateSix s).mass (spreadSix j) = (if j=0 then 1 else b) from
    ⟨funext (fun j => (this j).1.trans (this j).2.symm),funext (fun j => (this j).2)⟩
  intro j
  unfold blockSix spreadSix
  split_ifs <;> simp only [a,c,f,l,t,and_self]
end FormalResearch.Discrete.Paths.Fan
