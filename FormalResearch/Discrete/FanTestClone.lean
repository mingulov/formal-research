import FormalResearch.Discrete.FanTestUpper

/-!
# Even complemented tests survive cloning

A weight-preserving matching for each observed set gives
all joint zero-one pattern counts after replication. The
permutation may depend on the observed set.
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


variable {F₁ F₂ : X → I → Bool} {U₀ V₀ : Finset X} {o : I → Bool}


def TestWitness (k : ℕ) (β : Law V) (H G : X → V → Prop) :=
  ∀ S : Finset X, S.card ≤ k → ∃ σ : Equiv.Perm V,
    (∀ y, β.p y = β.p (σ y)) ∧ ∀ x ∈ S, ∀ y, H x y ↔ G x (σ y)

def SamePatterns (k : ℕ) (H G : X → V → Prop) :=
  ∀ S : Finset X, S.card ≤ k → ∀ u : X → Prop,
    (univ.filter (fun y => ∀ x ∈ S, H x y ↔ u x)).card =
    (univ.filter (fun y => ∀ x ∈ S, G x y ↔ u x)).card

theorem patterns_intersect {H G : X → V → Prop} (h : SamePatterns k H G) :
    SameIntersections k H G := by
  intro S s
  simpa using h S s (fun _ => True)

omit [Fintype X] in
theorem test_mass {H G : X → V → Prop} (h : TestWitness k β H G)
    (f : Y → X) (S : Finset Y) (s : S.card ≤ k) (u : Y → Prop) :
    β.mass (fun y => ∀ x ∈ S, H (f x) y ↔ u x) =
    β.mass (fun y => ∀ x ∈ S, G (f x) y ↔ u x) := by
  obtain ⟨σ,z,r⟩ := h (S.image f) (card_image_le.trans s)
  apply Fintype.sum_equiv σ
  intro y
  have t : (∀ x ∈ S, H (f x) y ↔ u x) ↔ (∀ x ∈ S, G (f x) (σ y) ↔ u x) :=
    forall_congr' fun x => forall_congr' fun t => by rw [r _ (mem_image_of_mem f t)]
  rw [z y]
  dsimp only
  split_ifs <;> first | rfl | tauto

omit [Fintype X] in
theorem test_clone [Nonempty Y] {H G : X → V → Prop} (h : TestWitness k β H G)
    (f : Y → X) (g : Y → V) (e : (uniform Y).map g = β) :
    SamePatterns k (fun i j => H (f i) (g j)) (fun i j => G (f i) (g j)) := by
  intro S s u
  have t := test_mass h f S s u
  rw [← e,Law.mass_map,Law.mass_map,mass_uniform,mass_uniform,
    div_left_inj' (by positivity),Nat.cast_inj,Fintype.card_subtype,Fintype.card_subtype] at t
  exact t

def DoublePatterns (k : ℕ) (R S : (Fin 2 → V) → Prop) :=
  SamePatterns k (fun x y => hit R y x) (fun x y => hit S y x) ∧
  SamePatterns k (hit R) (hit S)

theorem double_clone [Nonempty X] (f : Fin 2 → X → V)
    (e : (fun j => (uniform X).map (f j)) = p)
    (l : TestWitness k (p 0) (fun x y => hit R y x) (fun x y => hit R' y x))
    (r : TestWitness k (p 1) (hit R) (hit R')) :
    DoublePatterns k (fun z => R (act f z)) (fun z => R' (act f z)) := by
  have b (x y) : act f (sides x y) = sides (f 1 x) (f 0 y) := by funext j; fin_cases j <;> rfl
  unfold DoublePatterns hit
  simp only [b]
  exact ⟨test_clone l (f 1) (f 0) (congrFun e 0),test_clone r (f 0) (f 1) (congrFun e 1)⟩
end FormalResearch.Discrete.Paths.Fan
