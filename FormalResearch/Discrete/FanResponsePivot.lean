import FormalResearch.Discrete.FanResponseRow

/-!
# A pivot orthogonal to the measurements already chosen

Interpolation on the old coordinates converts a coordinate
vector into a direction invisible to all previous probes.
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


variable {F₀ : (X → ℝ) → Prop} {V₀ : Finset X} {Q₀ : Finset (X → ℝ)}
variable {u₀ v₀ w₀ f₀ : X → ℝ} {a₀ b₀ : ℝ}


omit [Fintype X] in
def axis (i : X) (j : X) : ℝ := if j = i then 1 else 0

theorem readout_axis (i : X) (r : X → ℝ) : readout (axis i) r = r i := by
  simp [axis,readout]

theorem pivot_orthogonal {i : X} (z : i ∉ V₀) (h : Interpolates V₀ Q₀ L) :
    ∃ w, OnCoords (insert i V₀) w ∧ w i = 1 ∧ ∀ r ∈ Q₀, readout w r = 0 := by
  obtain ⟨u,y,v,_⟩ := h (axis i)
  refine ⟨axis i-u,?_,by simp [axis,y i z],?_⟩
  · intro j k
    simp only [mem_insert,not_or] at k
    simp [axis,k.1,y j k.2]
  intro r k
  rw [readout_sub,v r k,sub_self]

theorem pivot_separates {i : X} (h : Separates V₀ Q₀)
    (g : OnCoords (insert i V₀) w₀) (z : w₀ i = 1) (k : ∀ r ∈ Q₀, readout w₀ r = 0)
    (t : readout w₀ f₀ ≠ 0) : Separates (insert i V₀) (insert f₀ Q₀) := by
  intro v l x
  have y : v-v i • w₀ = 0 := by
    apply h
    · intro j u
      by_cases ji : j = i
      · simp [ji,z]
      have a : j ∉ insert i V₀ := by simp [ji,u]
      simp [l j a,g j a]
    intro r r₀
    rw [readout_sub,readout_smul,k r r₀,x r (mem_insert_of_mem r₀),mul_zero,sub_self]
  have e := x f₀ (mem_insert_self _ _)
  rw [sub_eq_zero.mp y,readout_smul] at e
  have a := (mul_eq_zero.mp e).resolve_right t
  exact (sub_eq_zero.mp y).trans (by rw [a,zero_smul])
end FormalResearch.Discrete.Paths.Fan
