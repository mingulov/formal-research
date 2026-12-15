import FormalResearch.Discrete.FanSelectionCost

/-!
# A basis of uniformly stable measurement rows

Choose one row for each new coordinate. The interpolation
constant depends on the number of coordinates, not on the
ambient collection of possible rows.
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


variable {F₀ : (X → ℝ) → Prop} {V₀ : Finset X} {Q₀ : Finset (X → ℝ)}
variable {u₀ v₀ w₀ f₀ : X → ℝ} {a₀ b₀ : ℝ}


def selectionCost (a b : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => nextCost a b (selectionCost a b n)

theorem selection_pos (ha : 0 < a) (hb : 0 ≤ b) (n : ℕ) :
    0 < selectionCost a b n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih => rw [selectionCost,nextCost]; positivity

theorem select_rows (ha : 0 < a) (hb : 0 ≤ b)
    (low : ∀ v, 0 < scoreSize v → ∃ r, F₀ r ∧ a * scoreSize v ≤ |readout v r|)
    (high : ∀ r, F₀ r → ∀ v, |readout v r| ≤ b * scoreSize v) (S : Finset X) :
    ∃ T : Finset (X → ℝ), T.card = S.card ∧ (∀ r ∈ T, F₀ r) ∧ Separates S T ∧
      Interpolates S T (selectionCost a b S.card) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨∅,rfl,by simp,?_,?_⟩
    · exact fun v h _ => funext fun i => h i (notMem_empty _)
    intro v
    exact ⟨0,fun _ _ => rfl,by simp,by simp [scoreSize,measurements]⟩
  | insert i S z ih =>
    obtain ⟨T,e,q,h,k⟩ := ih
    obtain ⟨w,g,y,l⟩ := pivot_orthogonal z k
    have d : 0 < scoreSize w := lt_of_lt_of_le (by rw [y,abs_one]; exact zero_lt_one)
      (scoreSize_single w i)
    obtain ⟨r,j,p⟩ := low w d
    have t : readout w r ≠ 0 := abs_pos.mp ((mul_pos ha d).trans_le p)
    have u : r ∉ T := fun m => t (l r m)
    refine ⟨insert r T,by rw [card_insert_of_notMem u,card_insert_of_notMem z,e],?_,
      pivot_separates h g y l t,?_⟩
    · exact fun f v => (mem_insert.mp v).elim (fun k => k.symm ▸ j) (q f)
    rw [card_insert_of_notMem z,selectionCost]
    exact pivot_interpolates ha hb (selection_pos ha hb _).le p t g l (high r j) k

theorem stable_rows (ha : 0 < a) (hb : 0 ≤ b)
    (low : ∀ v, 0 < scoreSize v → ∃ r, F₀ r ∧ a * scoreSize v ≤ |readout v r|)
    (high : ∀ r, F₀ r → ∀ v, |readout v r| ≤ b * scoreSize v) :
    ∃ T : Finset (X → ℝ), T.card = Fintype.card X ∧ (∀ r ∈ T, F₀ r) ∧
      ∀ v, scoreSize v ≤ selectionCost a b (Fintype.card X) * measurements T v := by
  obtain ⟨T,e,q,h,k⟩ := select_rows ha hb low high univ
  rw [card_univ] at e k
  refine ⟨T,e,q,fun v => ?_⟩
  obtain ⟨u,_,l,z⟩ := k v
  have t : u-v = 0 := h _ (fun i r => False.elim (r (mem_univ i)))
    (fun r t => by rw [readout_sub,l r t,sub_self])
  exact (congrArg scoreSize (sub_eq_zero.mp t)).symm.trans_le z
end FormalResearch.Discrete.Paths.Fan
