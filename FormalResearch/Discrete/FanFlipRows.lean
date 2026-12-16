import FormalResearch.Discrete.FanFlipParameters

/-!
# One positive degree-balancing row

Leave row four at the ordinary degree. Shrink only row five,
which receives no sampler mass, to a single common letter.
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


def exactSix (g : FlipRoom P b a τ u) : Law (Fin 6) :=
  let w := splitTiny P b a u
  let v := 1-a-P-2*τ-w
  have n : 0 < v := sub_pos.mpr g.2.2
  ⟨sixWeights a P τ τ v w,fun i =>
    (six_pos g.1.2.1 g.1.1 g.1.2.2.1 g.1.2.2.1 n g.2.1 i).le,
    by rw [six_total]; unfold v; ring⟩

def trimSix (G : Fin 6 → Fin 6 → Prop) (i : Fin 6) := if i=5 then (fun j => j=1) else G i

theorem flip_support (g : FlipRoom P b a τ u) (s : SlotRoom b u) (j : Fin 2) (i : Fin 6) :
    0 < (sides (exactSix g) (lateSix s) j).p i := by
  fin_cases j
  · exact margin_support g.1 s 0 i
  exact six_pos g.1.2.1 g.1.1 g.1.2.2.1 g.1.2.2.1 (sub_pos.mpr g.2.2) g.2.1 i

theorem flip_columns (g : FlipRoom P b a τ u) (β : Law (Fin 6)) :
    columnMass (sides (exactSix g) β) (predicateSix (trimSix blockSix)) =
      columnMass (sides (exactSix g) β) (predicateSix (trimSix spreadSix)) := by
  funext y
  change (exactSix g).mass (fun i => trimSix blockSix i y) =
    (exactSix g).mass (fun i => trimSix spreadSix i y)
  fin_cases y <;> simp +decide [exactSix,Law.mass,Law.av,Fin.sum_univ_six,sixWeights,commonSix,
    otherSix,firstSix,lastSix,blockSix,spreadSix,trimSix]

theorem flip_rows (s : SlotRoom b u) (α : Law (Fin 6)) :
    let p := sides α (lateSix s)
    rowMass p (predicateSix (trimSix blockSix)) = rowMass p (predicateSix (trimSix spreadSix)) ∧
    rowMass p (predicateSix (trimSix spreadSix)) = (fun j => if j=5 then u else if j=0 then 1 else b) := by
  intro p
  have f : (lateSix s).mass (fun j => j = 1) = u := (lateSix s).mass_single 1
  obtain ⟨x,y⟩ := equal_rows s α
  constructor
  · funext i
    change (lateSix s).mass (trimSix blockSix i) = (lateSix s).mass (trimSix spreadSix i)
    by_cases h : i = 5
    · simp [trimSix,h]
    simpa [trimSix,h] using (show (lateSix s).mass (blockSix i) = (lateSix s).mass (spreadSix i)
      from congrFun x i)
  funext i
  change (lateSix s).mass (trimSix spreadSix i) = _
  by_cases h : i = 5
  · simpa [trimSix,h] using f
  simpa [trimSix,h] using (show (lateSix s).mass (spreadSix i) = (if i=0 then 1 else b)
    from congrFun y i)

theorem flip_density (g : FlipRoom P b a τ u) (s : SlotRoom b u) :
    let p := sides (exactSix g) (lateSix s)
    Paths.density p (predicateSix (trimSix blockSix)) = P ∧
    Paths.density p (predicateSix (trimSix spreadSix)) = P := by
  intro p
  obtain ⟨x,y⟩ := flip_rows s (exactSix g)
  have f : (exactSix g).av (fun j => if j=5 then u else if j=0 then (1:ℝ) else b) = P := by
    have e : splitTiny P b a u * (b-u) = a+(1-a)*b-P :=
      div_mul_cancel₀ _ (by linarith only [s.1,s.2.1] : b-u ≠ 0)
    simp +decide [exactSix,Law.av,Fin.sum_univ_six,sixWeights]
    linarith only [e]
  rw [← row_mean,← row_mean]
  change (exactSix g).av (rowMass p (predicateSix (trimSix blockSix))) = P ∧
    (exactSix g).av (rowMass p (predicateSix (trimSix spreadSix))) = P
  rw [x,y]
  exact ⟨f,f⟩
end FormalResearch.Discrete.Paths.Fan
