import FormalResearch.Discrete.FanFlipSwitch

/-!
# Pairing the two row fibers and the two column fibers

Equal positive masses give equally many uniform clones.
Index each transposition by its first letter.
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

variable {R' : (Fin 2 → V) → Prop} {A B : Type} [Fintype A] [Fintype B]


structure TwinFiber (f : X → Fin 6) (i j : Fin 6) (A : Type) where
  left : A → X
  right : A → X
  key : X → A
  first  : ∀ a, f (left a) = i
  second : ∀ a, f (right a) = j
  from_left : ∀ a, key (left a) = a
  from_right : ∀ a, key (right a) = a
  to_left : ∀ x, f x = i → left (key x) = x
  to_right : ∀ x, f x = j → right (key x) = x

theorem pair_uniform [Nonempty X] (f : X → Fin 6) (i j : Fin 6) (d : i ≠ j)
    (n : 0 < ((uniform X).map f).p i)
    (h : ((uniform X).map f).p i = ((uniform X).map f).p j) :
    ∃ (A : Type) (_ : Fintype A), Nonempty (TwinFiber f i j A) := by
  let A := {x // f x = i}
  let B := {x // f x = j}
  obtain ⟨x,_,e⟩ := (uniform X).preimage_pos f i n
  let t : A := ⟨x,e⟩
  have b : Fintype.card A = Fintype.card B := by
    rw [← fiber_pos,← fiber_pos,mass_uniform,mass_uniform,
      div_left_inj' (by positivity),Nat.cast_inj] at h
    convert h using 2
  let q := Fintype.equivOfCardEq b
  let key (x : X) : A := if l : f x = i then ⟨x,l⟩ else if r : f x = j then q.symm ⟨x,r⟩ else t
  refine ⟨A,inferInstance,⟨⟨Subtype.val,fun a => (q a).val,key,fun a => a.property,
    fun a => (q a).property,?_,?_,?_,?_⟩⟩⟩
  · intro a; exact dif_pos a.property
  · intro a
    have z : f (q a).val ≠ i := fun v => d (v.symm.trans (q a).property)
    unfold key
    rw [dif_neg z,dif_pos (q a).property]
    exact q.symm_apply_apply a
  · intro a h; simp [key,h]
  intro a h
  have z : f a ≠ i := fun v => d (v.symm.trans h)
  unfold key
  rw [dif_neg z,dif_pos h,q.apply_symm_apply]
end FormalResearch.Discrete.Paths.Fan
