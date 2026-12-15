import FormalResearch.Discrete.FanTestPair

/-!
# Common denominators for both priors

Use signed integer numerators so intermediate subtractions
need no order conditions. Nonnegativity is only needed when
the uniform fibers are constructed.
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


def TestGrid (n : ℕ) (x : ℝ) := ∃ i : ℤ, (i:ℝ) = n*x

theorem tg_zero (n : ℕ) : TestGrid n 0 := ⟨0,by simp⟩

theorem tg_nat (n i : ℕ) : TestGrid n i := ⟨(n:ℤ)*i,by simp⟩

theorem tg_one (n : ℕ) : TestGrid n 1 := ⟨n,by simp⟩

theorem tg_inv (z : 0 < n) : TestGrid n (1/(n:ℝ)) :=
  ⟨1,by push_cast; field_simp⟩

theorem tg_add (a : TestGrid n x) (b : TestGrid n y) : TestGrid n (x+y) := by
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := b
  exact ⟨i+j,by rw [Int.cast_add,u,v,mul_add]⟩

theorem tg_sub (a : TestGrid n x) (b : TestGrid n y) : TestGrid n (x-y) := by
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := b
  exact ⟨i-j,by rw [Int.cast_sub,u,v,mul_sub]⟩

theorem tg_mul (a : TestGrid n x) (b : TestGrid m y) : TestGrid (n*m) (x*y) := by
  obtain ⟨i,u⟩ := a
  obtain ⟨j,v⟩ := b
  exact ⟨i*j,by rw [Int.cast_mul,u,v,Nat.cast_mul]; ring⟩

theorem tg_scale (a : TestGrid n x) (m : ℕ) : TestGrid n (m*x) := by
  simpa using tg_mul (tg_nat 1 m) a

theorem tg_extend (a : TestGrid n x) (t : n ∣ m) : TestGrid m x := by
  obtain ⟨r,rfl⟩ := t
  simpa using tg_mul a (tg_one r)

theorem tg_sum {g : V → ℝ} (t : ∀ i, TestGrid n (g i)) : TestGrid n (∑ i, g i) := by
  choose i z using t
  exact ⟨∑ j, i j,by simp only [Int.cast_sum,z,mul_sum]⟩

theorem tg_gate {C : Prop} [Decidable C] (t : TestGrid n x) :
    TestGrid n (x*(if C then 1 else 0)) := by
  split
  · simpa using t
  simp [tg_zero]
end FormalResearch.Discrete.Paths.Fan
