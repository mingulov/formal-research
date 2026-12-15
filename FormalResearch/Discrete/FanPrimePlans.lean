import FormalResearch.Discrete.FanPrimeProbe

/-!
# Disjoint supports for all nonempty pins

Pay each high row on the complement of both small blocks.
A common later pin can then charge only one type of row.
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



def ratioOffer (δ : Bool) (d : ℕ) := (2/3:ℝ) + (if δ then 3/2 else 1)*(4/9)^d

def ratioPart (i : Fin 4) (y : Fin 4) := if i=0 ∨ i=1 then y=i else y≠0 ∧ y≠1

def ratioPlan (I : Type) [Fintype I] [DecidableEq I] (i : Fin 4) :=
  iid I (restrictLaw ratioColumns (ratioPart i))

def ratioCharge (δ : Bool) (d : ℕ) (i : Fin 4) :=
  if i=0 then (3/16:ℝ)*(4/9)^d
  else if i=1 then (if δ then (3/32:ℝ)*(4/9)^d else 0)
  else ratioRows.p i

theorem ratio_offer_range (δ : Bool) (h : 2 ≤ d) : 0 < ratioOffer δ d ∧ ratioOffer δ d ≤ 1 := by
  have a : (4/9:ℝ)^d ≤ (4/9:ℝ)^2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have b : 0 < (4/9:ℝ)^d := by positivity
  cases δ <;> norm_num [ratioOffer] <;> constructor <;> linarith

theorem ratio_total (δ : Bool) (d : ℕ) :
    ∑ i, ratioCharge δ d i = 3/16*ratioOffer δ d := by
  cases δ <;> simp +decide [ratioCharge,ratioRows,Fin.sum_univ_four,ratioOffer] <;> ring

theorem ratio_part (i : Fin 4) :
    ratioColumns.mass (ratioPart i) = if i=0 ∨ i=1 then 1/12 else 5/6 := by
  fin_cases i <;> norm_num +decide [ratioColumns,Law.mass,Law.av,Fin.sum_univ_four,ratioPart]

theorem ratio_part_pos (i : Fin 4) : 0 < ratioColumns.mass (ratioPart i) := by
  rw [ratio_part]
  split <;> norm_num

theorem ratio_batch (δ : Bool) (J : Finset I) :
    GoodBatch J (ratioHit δ) (ratioCharge δ J.card) (ratioPlan I) := by
  intro i
  constructor
  · cases δ <;> fin_cases i <;> simp +decide [ratioCharge,ratioRows] <;> positivity
  intro p x t j _
  have g : ratioPart i (x j) := ((restrict_pos (ratio_part_pos i) (x j)).mp
    (block_support t j)).2
  cases δ <;> fin_cases i <;> simp +decide [ratioHit,ratioPart,ratioCharge] at g p ⊢ <;> tauto

theorem ratio_avoid {x : I → Fin 4} {i : Fin 4} (j : I) (h : j ∈ S) (f : ¬ratioPart i (x j)) :
    leafCost (3/16) (ratioPlan I i) S x = 0 := by
  have w : (ratioPlan I i).mass (onSet S x) = 0 :=
    by_contra (fun t => f (low_matched (ratio_part_pos i) x t j h))
  rw [leafCost,w,mul_zero]
end FormalResearch.Discrete.Paths.Fan
