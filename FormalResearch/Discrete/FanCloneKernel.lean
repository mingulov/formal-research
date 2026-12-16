import FormalResearch.Discrete.FanMarginSwitch

/-!
# Conditional refinement of letters

Replace each coarse label by a fresh independent reference draw
within its fiber, conditional on the entire coarse assignment.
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


def blend (p : Law X) (k : X → Law Y) : Law Y where
  p y := p.av fun x => (k x).p y
  nn y := sum_nonneg fun x _ => mul_nonneg (p.nn x) ((k x).nn y)
  total := by
    rw [← av_sum p univ (fun x y => (k x).p y)]
    simp only [Law.total,Law.av_const]

theorem blend_mass (p : Law X) (k : X → Law Y) (F : Y → Prop) :
    (blend p k).mass F = p.av (fun x => (k x).mass F) := by
  simp only [blend,Law.mass,Law.av,sum_mul,mul_sum,mul_assoc]
  exact sum_comm

theorem blend_support {p : Law X} {k : X → Law Y} {y : Y}
    (h : 0 < (blend p k).p y) : ∃ x, 0 < p.p x ∧ 0 < (k x).p y := by
  by_contra v
  have z : (blend p k).p y = 0 := by
    change p.av _ = 0
    conv_rhs => rw [← p.av_const 0]
    apply Law.av_congr
    intro x hx
    exact le_antisymm (le_of_not_gt (fun b => v ⟨x,hx,b⟩)) ((k x).nn _)
  exact h.ne' z

def refineLetters (p : Fin r → Law V) (f : Fin r → V → X) (z : Assignment r I X) :=
  block fun j => block fun i => restrictLaw (p j) (fun y => f j y = z j i)

theorem fiber_pos (p : Law V) (f : V → X) (x : X) :
    p.mass (fun y => f y = x) = (p.map f).p x := by
  rw [← Law.mass_single,Law.mass_map]

theorem refine_support {p : Fin r → Law V} {f : Fin r → V → X}
    {z : Assignment r I X} {a : Assignment r I V}
    (h : ∀ j i, 0 < ((p j).map (f j)).p (z j i)) (t : 0 < (refineLetters p f z).p a) :
    coarse I f a = z := by
  funext j i
  have b := block_support (block_support t j) i
  have n : 0 < (p j).mass (fun y => f j y = z j i) := by rw [fiber_pos]; exact h j i
  exact ((restrict_pos n _).mp b).2

theorem refine_single (p : Law V) (f : V → X) {x : X} (h : 0 < (p.map f).p x)
    (a : V) (t : x = f a) :
    (restrictLaw p (fun y => f y = x)).p a = p.p a / (p.map f).p (f a) := by
  subst x
  have n : 0 < p.mass (fun y => f y = f a) := by rw [fiber_pos]; exact h
  have g := restrict_mass p n (fun y => y=a)
  rw [Law.mass_single,fiber_pos] at g
  rw [eq_div_iff h.ne',mul_comm,g]
  have e : (fun y => f y = f a ∧ y=a) = (fun y => y=a) := by
    funext y
    exact propext ⟨And.right,fun t => ⟨congrArg f t,t⟩⟩
  rw [e,Law.mass_single]
end FormalResearch.Discrete.Paths.Fan
