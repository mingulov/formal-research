import FormalResearch.Discrete.FanPadFrame

/-!
# Integrality of the exact padding count

At density P and total side n, the mild condition nP≥1
suffices to cover all new diagonal cells.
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

variable {H₁ H₂ : (Fin 2 → X) → Prop} {M : Finset ((X ⊕ Y) × (X ⊕ Y))}


def ExactFrame (M : Finset ((X ⊕ Y) × (X ⊕ Y))) (P : ℝ) :=
  extras X Y ⊆ M ∧ M ⊆ border X Y ∧
  (M.card:ℝ) = P * (Fintype.card (X ⊕ Y):ℝ)^2 - P * (Fintype.card X:ℝ)^2

theorem frame_exists (hp : 0 < P) (pl : P < 1)
    (a : FeasibleCount (Fintype.card X) P) (b : FeasibleCount (Fintype.card (X ⊕ Y)) P)
    (g : 1 ≤ P * Fintype.card (X ⊕ Y)) :
    ∃ M : Finset ((X ⊕ Y) × (X ⊕ Y)), ExactFrame M P := by
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := b
  have n : (Fintype.card Y:ℝ) + i ≤ j := by
    rw [u,v,Fintype.card_sum,Nat.cast_add]
    rw [Fintype.card_sum,Nat.cast_add] at g
    linarith only [mul_le_mul_of_nonneg_right g (Nat.cast_nonneg (Fintype.card Y) : (0:ℝ) ≤ _),
      mul_nonneg (mul_nonneg hp.le (Nat.cast_nonneg (Fintype.card X) : (0:ℝ) ≤ _))
        (Nat.cast_nonneg (Fintype.card Y) : (0:ℝ) ≤ _)]
  have l : Fintype.card Y + i ≤ j := by exact_mod_cast n
  have t : (j:ℝ) ≤ (border X Y).card + i := by
    have e : ((border X Y).card:ℝ) + (Fintype.card X:ℝ)^2 = (Fintype.card (X ⊕ Y):ℝ)^2 := by
      exact_mod_cast (frame_sizes X Y).2.2
    rw [u,v,← e]
    linarith only [mul_le_of_le_one_left (Nat.cast_nonneg (border X Y).card : (0:ℝ) ≤ _) pl.le]
  have z : j ≤ (border X Y).card + i := by exact_mod_cast t
  obtain ⟨M,k,w,e⟩ := frame_pick (X:=X) (Y:=Y) (k:=j-i) (by omega) (by omega)
  exact ⟨M,k,w,by rw [e,Nat.cast_sub (by omega : i ≤ j),u,v]⟩

def framed (M : Finset ((X ⊕ Y) × (X ⊕ Y))) (R : (Fin 2 → X) → Prop)
    (z : Fin 2 → (X ⊕ Y)) : Prop :=
  match z 1, z 0 with
  | .inl x, .inl y => hit R y x
  | x, y => (x,y) ∈ M

theorem frame_count (h : ExactFrame M P) (R : (Fin 2 → X) → Prop) :
    (occupied (framed M R)).card = (occupied R).card + M.card := by
  have b (x y : X) : ((Sum.inl x,Sum.inl y) : (X ⊕ Y) × (X ⊕ Y)) ∉ M :=
    fun m => (mem_sdiff.mp (h.2.1 m)).2 (mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩)
  have f : occupied (framed M R) = (occupied R).image (inside Y) ∪ M := by
    have c (i j : X) : hit (framed M R) (.inl j) (.inl i) = hit R j i := rfl
    ext ⟨i,j⟩
    cases i <;> cases j <;> simp [occupied,inside,c,b]
    all_goals rfl
  have z : Disjoint ((occupied R).image (inside Y)) M := by
    apply disjoint_left.mpr
    intro w k
    obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp k
    exact b x y
  rw [f,card_union_of_disjoint z,card_image_of_injective _ (inside_inj Y)]

theorem framed_density [Nonempty X] (h : ExactFrame M P) (e : Paths.density (uniformPair X) H₁ = P) :
    Paths.density (uniformPair (X ⊕ Y)) (framed M H₁) = P := by
  rw [density_count_iff,frame_count h,Nat.cast_add,(density_count_iff _ _).mp e,h.2.2]
  ring
end FormalResearch.Discrete.Paths.Fan
