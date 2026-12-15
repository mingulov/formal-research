import FormalResearch.Discrete.FanCloneInvariant

/-!
# Uniform realizations of rational laws

Clearing denominators gives each label its own finite fiber.
Two rational priors can be represented on one uniform alphabet.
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


def RationalLaw (p : Law V) := ∀ i, ∃ t : ℚ, (t:ℝ) = p.p i

theorem clear_priors (h : RationalLaw β) :
    ∃ (N : ℕ) (m : V → ℕ), 0 < N ∧ (∑ i, m i) = N ∧ ∀ i, (m i:ℝ) = N * β.p i := by
  choose t u using h
  let N := ∏ i, (t i).den
  let m (i) := (t i).num.natAbs * (N / (t i).den)
  have f (i) : (m i:ℝ) = N * β.p i := by
    have d : (t i).den ∣ N := dvd_prod_of_mem (fun j => (t j).den) (mem_univ i)
    have z := (t i).den_pos
    have n : 0 ≤ (t i).num := Rat.num_nonneg.mpr (Rat.cast_nonneg (K:=ℝ) |>.mp
      (by rw [u]; exact β.nn _))
    have v : ((t i).num.natAbs : ℝ) = (t i).num := by
      rw [← Int.cast_natCast,Int.natAbs_of_nonneg n]
    rw [← u,Rat.cast_def]
    unfold m
    rw [Nat.cast_mul,Nat.cast_div d (by positivity),v]
    ring
  refine ⟨N,m,prod_pos (fun i _ => (t i).den_pos),?_,f⟩
  apply Nat.cast_injective (R:=ℝ)
  rw [Nat.cast_sum,sum_congr rfl (fun i _ => f i),← mul_sum,β.total,mul_one]

theorem same_law {p q : Law V} (h : ∀ i, p.p i = q.p i) : p = q := by
  cases p
  cases q
  simp only [Law.mk.injEq]
  exact funext h

theorem rational_uniform (h : RationalLaw β) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (f : X → V), (uniform X).map f = β := by
  obtain ⟨N,m,n,t,u⟩ := clear_priors h
  let X := Σ i : V, Fin (m i)
  have e : Fintype.card X = N := by simp [X,Fintype.card_sigma,t]
  have : Nonempty X := Fintype.card_pos_iff.mp (by rwa [e])
  refine ⟨X,inferInstance,inferInstance,Sigma.fst,same_law ?_⟩
  intro i
  rw [← Law.mass_single,Law.mass_map,Law.mass,Law.av,Fintype.sum_sigma]
  simp only [uniform,e,mul_ite,mul_one,mul_zero]
  simp [sum_ite_eq',u]
  field_simp
end FormalResearch.Discrete.Paths.Fan
