import FormalResearch.Discrete.FanTollHeavy

/-!
# A sharp fixed-instance guarantee at a finite alphabet cap
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {s q : Law V} {H : Finset V} {u : ℝ} {m M : ℕ}

theorem toll_small (v : 1 ≤ a) (hp : 1/2 ≤ P) (pl : P ≤ 1)
    (u : P^a ≤ 1/2) (q : Paths.density p R = P)
    (size : Fintype.card V ≤ m+1) (d : (m:ℝ)*P^a ≤ 1) :
    gameFree p R P a := by
  by_contra! h
  have g := toll_massive hp ((brush_means p R).2.trans q)
    (fun _ z => (mem_filter.mp z).2) (toll_high h) u
  have b : 0 ≤ P := by linarith only [hp]
  have f := toll_proper (p 0) ((brush_means p R).1.trans q)
    (show P^a ≤ P by simpa only [pow_one] using pow_le_pow_of_le_one b pl v)
  have e : (tollSet R (p 0) (P^a)).card ≤ m := by omega
  exact g.not_ge ((mul_le_mul_of_nonneg_right (by exact_mod_cast e) (pow_nonneg b a)).trans d)

/-- The constant is allowed to depend on the entire instance, not just
on the cap. Only the two growing parameters are quantified afterward. -/
def tollFixed (a M : ℕ) (P : ℝ) :=
  ∀ {V : Type} [Fintype V], Fintype.card V ≤ M →
    ∀ (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop), Paths.density p R = P → ∃ C : ℝ,
      ∀ d b : ℕ, 1 ≤ d → a-1 ≤ b → Atomic (clusterPattern d (a-1) b) p R C

def tollUniform (a M : ℕ) (P : ℝ) :=
  ∃ C : ℝ, ∀ d b : ℕ, 1 ≤ d → a-1 ≤ b → FiniteAt (clusterPattern d (a-1) b) M P C

theorem toll_upper (v : 1 ≤ a) (hp : 1/2 ≤ P) (pl : P ≤ 1)
    (u : P^a ≤ 1/2) (d : (m:ℝ)*P^a ≤ 1) :
    tollFixed a (m+1) P := by
  intro V _ size p R e
  rw [game_instance_iff (by linarith only [hp]) e,Nat.sub_add_cancel v]
  exact toll_small v hp pl u e size d

end FormalResearch.Discrete.Paths.Fan
