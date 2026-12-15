import FormalResearch.Discrete.FanBranchConditional

/-!
# Exact factorization of the individual atomic optimum

Upper bounds use products of component laws. Lower bounds hold for
all couplings, using successive conditioning, not an independence
assumption on the joint optimizer.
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


theorem atomic_paste (g : DisjointStars D) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P)
    (a : ∀ i, Atomic (crop D (children D i)) p R (cost i)) : Atomic D p R (∏ i, cost i) := by
  obtain ⟨μ,u,v⟩ := paste_from g hp pl e a univ
  refine ⟨μ,fun z hz w => u z hz w (mem_univ _),?_⟩
  intro T x
  rw [e]
  exact v T x

theorem atomic_tensor_lower (g : DisjointStars D) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) (w : ∀ i, 0 < cost i)
    (l : ∀ i c, Atomic (crop D (children D i)) p R c → cost i ≤ c)
    (h : Atomic D p R C) : (∏ i, cost i) ≤ C := by
  obtain ⟨ν,u,v⟩ := h
  have b (S : Finset I) : ReservedBound D S p P (C / ∏ i ∈ S, cost i) ν := by
    induction S using Finset.induction_on with
    | empty =>
      intro T _ x
      rw [prod_empty,div_one,← e]
      exact v T x
    | @insert i S n ih =>
      rw [prod_insert n,mul_comm (cost i),← div_div]
      exact reserve_divide g n hp pl e u ih (w i) (l i)
  obtain ⟨x,_⟩ := ν.exists_pos
  have a := b univ (fun _ => ∅) (by simp [reserve]) x
  apply (one_le_div (prod_pos (fun i _ => w i))).mp
  simpa [pin,Paths.price,Law.mass,Law.av_const] using a

theorem atomic_tensor_iff (g : DisjointStars D) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P)
    (h : ∀ i c, Atomic (crop D (children D i)) p R c ↔ cost i ≤ c) :
    Atomic D p R C ↔ (∏ i, cost i) ≤ C := by
  have a (i) := (h i _).mpr le_rfl
  exact ⟨atomic_tensor_lower g hp pl e (fun i => zero_lt_one.trans_le (cap_ge_one (a i)))
      (fun i c => (h i c).mp),
    enlarge (atomic_paste g hp pl e a)⟩
end FormalResearch.Discrete.Paths.Fan
