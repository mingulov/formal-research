import FormalResearch.Discrete.FanClonePin

/-!
# Invariance of atomic prices under arbitrary letter splitting

The coarse map may be different in every part. The pattern is
arbitrary, not just a forest. Positive density suffices; no
assumption on the sizes or masses of individual fibers is needed.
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


theorem clone_iff {A : Pattern r I E} (p : Fin r → Law V) (f : Fin r → V → X)
    (R : (Fin r → X) → Prop) (e : 0 < Paths.density (fun j => (p j).map (f j)) R) :
    Atomic A p (fun z => R (act f z)) C ↔ Atomic A (fun j => (p j).map (f j)) R C := by
  refine ⟨coarse_atomic p f R,?_⟩
  rintro ⟨w,z,h⟩
  have t := atom_support (A:=A) e h
  refine ⟨blend w (refineLetters p f),?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,k⟩ := blend_support hy
    have v := z x hx
    rw [← refine_support (t x hx) k] at v
    exact fun u => v u
  intro T x
  let a := (Paths.prior p).mass (pin T x)
  let b := (Paths.prior (fun j => (p j).map (f j))).mass (pin T (coarse I f x))
  have an : 0 ≤ a := Law.mass_nonneg _ _
  have bn : 0 ≤ b := Law.mass_nonneg _ _
  rw [coarse_density,blend_pin p f T x w t,mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (h T (coarse I f x)) (div_nonneg an bn)).trans ?_
  change a/b*(C*b) ≤ C*a
  rcases bn.eq_or_lt with k|k
  · obtain ⟨y,_⟩ := w.exists_pos
    have u : 1 ≤ C := by
      simpa [pin,Paths.price,Law.mass,Law.av_const] using h (fun _ => ∅) y
    rw [← k,mul_zero,mul_zero]
    exact mul_nonneg (zero_le_one.trans u) an
  rw [mul_left_comm,div_mul_cancel₀ _ k.ne']
end FormalResearch.Discrete.Paths.Fan
