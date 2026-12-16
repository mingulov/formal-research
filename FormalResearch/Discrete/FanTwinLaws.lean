import FormalResearch.Discrete.FanExclusiveAtom

/-!
# Equal row statistics on one four-letter alphabet

On the aligned instance every low row uses the first event.
On the other instance use both events. The later prior, earlier
prior and each of the four row masses are unchanged.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


variable {W A B q c u : ℝ}


variable {β γ ν : Law V} {H F : V → Prop} {S : Finset I}


variable {G : V → V → Prop} {α δ : V → ℝ}


variable {D : Pattern 2 I E} {i : I} {m : V → (I → V) → ℝ} {M C : ℝ}


variable {T K : Scope 2 I} {α₀ β₀ : Law Bool} {μ : Law (Assignment 2 I Bool)}


variable {r z Q Y : ℝ}


variable {h l b₀ : V → ℝ} {M₀ : ℝ}


variable {θ : Law V} {σ ρ : V → Law (I → V)}


variable {v y₀ τ : ℝ}


variable {η₄ τ₄ : Law (Fin 4)} {A₄ B₄ : Fin 4 → Prop}


def quadWeights (a b c x : ℝ) : Fin 4 → ℝ := ![a,b,c,x]

theorem quad_sum (a b c x : ℝ) : ∑ i, quadWeights a b c x i = a+b+c+x := by
  rw [Fin.sum_univ_four]
  rfl

theorem quad_nonneg (an : 0 ≤ a) (bn : 0 ≤ b) (cn : 0 ≤ c) (xn : 0 ≤ x) :
    ∀ i, 0 ≤ quadWeights a b c x i := by
  intro i
  fin_cases i <;> simp [quadWeights,an,bn,cn,xn]

def earlyFour (hp : 0 < P) (g : Room d P q a) : Law (Fin 4) :=
  ⟨quadWeights a (P/2) ((1-a)/2) ((1-a-P)/2),
    quad_nonneg g.2.2.1.le (by positivity) (by linarith [g.2.2.2.1])
      (by linarith [g.2.2.2.1]),by rw [quad_sum]; ring⟩

def lateFour (hp : 0 < P) (pl : P < 1) (qn : 0 < q) (ql : q < 1) : Law (Fin 4) :=
  let b := P*q
  have n : 0 < b := mul_pos hp qn
  have l : 0 < 1-b := sub_pos.mpr ((mul_le_of_le_one_right hp.le ql.le).trans_lt pl)
  ⟨quadWeights (b^2) (b*(1-b)) (b*(1-b)) ((1-b)^2),
    quad_nonneg (sq_nonneg _) (by positivity) (by positivity) (sq_nonneg _),
    by rw [quad_sum]; ring⟩

def sideA (y : Fin 4) := y = 0 ∨ y = 1
def sideB (y : Fin 4) := y = 0 ∨ y = 2

def aligned (i y : Fin 4) := i = 0 ∨ sideA y
def crossed (i y : Fin 4) := i = 0 ∨ if i = 2 then sideB y else sideA y

def predicateFour (G : Fin 4 → Fin 4 → Prop) (z : Fin 2 → Fin 4) := G (z 1) (z 0)

theorem late_prob (hp : 0 < P) (pl : P < 1) (qn : 0 < q) (ql : q < 1) :
    let β := lateFour hp pl qn ql
    β.mass sideA = P*q ∧ β.mass sideB = P*q ∧ 0 < β.p 1 := by
  intro β
  have n := sub_pos.mpr ((mul_le_of_le_one_right hp.le ql.le).trans_lt pl)
  constructor
  · rw [Law.mass,Law.av,Fin.sum_univ_four]
    rw [if_pos (show sideA 0 by unfold sideA; decide),
      if_pos (show sideA 1 by unfold sideA; decide),
      if_neg (show ¬sideA 2 by unfold sideA; decide),
      if_neg (show ¬sideA 3 by unfold sideA; decide)]
    simp only [mul_zero,mul_one,add_zero]
    change (P*q)^2 + (P*q)*(1-P*q) = P*q
    ring
  constructor
  · rw [Law.mass,Law.av,Fin.sum_univ_four]
    rw [if_pos (show sideB 0 by unfold sideB; decide),
      if_neg (show ¬sideB 1 by unfold sideB; decide),
      if_pos (show sideB 2 by unfold sideB; decide),
      if_neg (show ¬sideB 3 by unfold sideB; decide)]
    simp only [mul_zero,mul_one,add_zero]
    change (P*q)^2 + (P*q)*(1-P*q) = P*q
    ring
  · exact mul_pos (mul_pos hp qn) n

theorem rows_four (β : Law (Fin 4)) (s : β.mass sideA = b) (t : β.mass sideB = b) (i : Fin 4) :
    β.mass (aligned i) = (if i=0 then 1 else b) ∧
    β.mass (crossed i) = (if i=0 then 1 else b) := by
  by_cases k : i = 0
  · simp [k,aligned,crossed,Law.mass,Law.av_const]
  have u : aligned i = sideA := by funext y; simp [aligned,k]
  rw [u,s,if_neg k]
  by_cases h : i = 2
  · have c : crossed i = sideB := by funext y; simp [crossed,h]
    rw [c,t]; exact ⟨rfl,rfl⟩
  · have c : crossed i = sideA := by funext y; simp [crossed,k,h]
    rw [c,s]; exact ⟨rfl,rfl⟩
end FormalResearch.Discrete.Paths.Fan
