import FormalResearch.Discrete.FanCloneKernel

/-!
# Every cylinder is preserved under conditional refinement

The lifted mass of a fine event is its coarse event mass times
the reference ratio. The formula includes zero-prior events.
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


theorem refine_pin (p : Fin r → Law V) (f : Fin r → V → X) (T : Scope r I)
    (a : Assignment r I V) (z : Assignment r I X)
    (h : ∀ j i, 0 < ((p j).map (f j)).p (z j i)) :
    (refineLetters p f z).mass (pin T a) =
      (Paths.prior p).mass (pin T a) /
        (Paths.prior (fun j => (p j).map (f j))).mass (pin T (coarse I f a)) *
        (if pin T (coarse I f a) z then 1 else 0) := by
  by_cases k : pin T (coarse I f a) z
  · rw [if_pos k,mul_one,pin_mass,pin_mass,← prod_div_distrib]
    refine (block_mass (fun j => block fun i => restrictLaw (p j) (fun y => f j y = z j i))
      (fun j x => onSet (T j) (a j) x)).trans ?_
    apply prod_congr rfl
    intro j _
    rw [onSet_prob,← prod_div_distrib]
    exact prod_congr rfl fun i hi => refine_single (p j) (f j) (h j i) _ (k j i hi)
  rw [if_neg k,mul_zero,Law.mass]
  conv_rhs => rw [← (refineLetters p f z).av_const 0]
  apply Law.av_congr
  intro x hx
  have t := refine_support h hx
  exact if_neg (fun m => k (fun j i hi => by rw [← t]; exact congrArg (f j) (m j i hi)))

theorem blend_pin (p : Fin r → Law V) (f : Fin r → V → X) (T : Scope r I)
    (a : Assignment r I V) (w : Law (Assignment r I X))
    (h : ∀ z, 0 < w.p z → ∀ j i, 0 < ((p j).map (f j)).p (z j i)) :
    (blend w (refineLetters p f)).mass (pin T a) =
      (Paths.prior p).mass (pin T a) /
        (Paths.prior (fun j => (p j).map (f j))).mass (pin T (coarse I f a)) *
        w.mass (pin T (coarse I f a)) := by
  rw [blend_mass]
  conv_rhs => rhs; rw [Law.mass]
  rw [← Law.av_scale]
  exact w.av_congr (fun z hz => refine_pin p f T a z (h z hz))

theorem atom_support {A : Pattern r I E} {w : Law (Assignment r I X)}
    {p : Fin r → Law X} (hp : 0 < P)
    (h : ∀ T z, P ^ Paths.price (paths A) T * w.mass (pin T z) ≤ C*(Paths.prior p).mass (pin T z))
    (z : Assignment r I X) (hz : 0 < w.p z) (j : Fin r) (i : I) :
    0 < (p j).p (z j i) := by
  have u : pin (fun _ => univ) z = (fun x => x = z) := by
    funext x
    exact propext ⟨fun k => funext (fun j => funext (fun i => k j i (mem_univ _))),
      fun e j i _ => by rw [e]⟩
  have g := h (fun _ => univ) z
  rw [u,Law.mass_single,Law.mass_single] at g
  have t := (mul_pos (pow_pos hp _) hz).trans_le g
  have b := ((Paths.prior p).nn z).lt_of_ne (by intro k; rw [← k,mul_zero] at t; exact t.false)
  exact block_support (block_support b j) i
end FormalResearch.Discrete.Paths.Fan
