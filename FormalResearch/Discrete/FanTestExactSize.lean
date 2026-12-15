import FormalResearch.Discrete.FanTestEarlierMesh

/-!
# Uniform realization at an explicit size

Realize each grid prior separately on the same alphabet.
No product of the two alphabet sizes is taken.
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


variable {a₁ a₂ i₁ i₂ : I} {ξ : ZMod 2}


variable {α₆ β₆ : Law (TestLetter I)}


theorem fixed_grid_prior [NeZero n] (t : ∀ i, TestGrid n (β.p i)) :
    ∃ f : Fin n → V, (uniform (Fin n)).map f = β := by
  obtain ⟨X,_,_,f,e,h⟩ := finite_grid_prior (NeZero.pos n) t
  let σ := Fintype.equivFinOfCardEq e
  refine ⟨fun i => f (σ.symm i),?_⟩
  rw [← h]
  apply same_law
  intro i
  rw [← Law.mass_single,← Law.mass_single,Law.mass_map,Law.mass_map]
  apply Fintype.sum_equiv σ.symm
  intro j
  simp [uniform,e]

theorem fixed_grid_pair [NeZero n] (h : ∀ j i, TestGrid n ((p j).p i)) :
    ∃ f : Fin 2 → Fin n → V, (fun j => (uniform (Fin n)).map (f j)) = p := by
  choose f z using fun j => fixed_grid_prior (h j)
  exact ⟨f,funext z⟩

theorem test_uniform_size (h : a₁ ≠ a₂) (l : 2 < Fintype.card I) (e : Even (Fintype.card I))
    (u : k+1 < Fintype.card I) [NeZero n] (m : cloneWidth I ∣ n) :
    ∃ R S : (Fin 2 → Fin n) → Prop, TestPair k R S := by
  let p := sides (tagEarlier h) (tagLater a₁ a₂)
  have t : ∀ j i, TestGrid n ((p j).p i) := by
    intro j i
    fin_cases j
    · exact tg_extend (later_mesh _ _ _) m
    exact tg_extend (earlier_mesh h _) m
  obtain ⟨f,z⟩ := fixed_grid_pair t
  let R (δ : ZMod 2) := fun x => parityRule a₁ a₂ δ (act f x)
  have d (δ : ZMod 2) : Paths.density (uniformPair (Fin n)) (R δ) = 1/3 := by
    unfold R
    rw [coarse_density]
    change Paths.density (fun i => (uniform (Fin n)).map (f i)) _ = _
    rw [z]
    exact test_density h l _
  have g (δ : ZMod 2) : Atomic (starCopies 1 2) (uniformPair (Fin n)) (R δ) 1 ↔
      Atomic (starCopies 1 2) p (parityRule a₁ a₂ δ) 1 := by
    have r : 0 < Paths.density (fun i => (uniform (Fin n)).map (f i)) (parityRule a₁ a₂ δ) := by
      rw [z]
      exact lt_of_lt_of_eq (by norm_num) (test_density h l _).symm
    have b := clone_iff (A:=starCopies 1 2) (C:=1) (uniformPair (Fin n)) f
      (parityRule a₁ a₂ δ) r
    change Atomic _ (uniformPair (Fin n)) (R δ) _ ↔
      Atomic _ (fun i => (uniform (Fin n)).map (f i)) _ _ at b
    rwa [z] at b
  exact ⟨R 0,R 1,d 0,d 1,parity_clone _ _ (earlier_flat h) (later_flat _ _) u f z,
    mt (g 0).mp (test_nonunit h l e),(g 1).mpr (test_unit h l e)⟩
end FormalResearch.Discrete.Paths.Fan
