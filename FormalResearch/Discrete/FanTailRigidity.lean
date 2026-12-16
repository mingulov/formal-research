import FormalResearch.Discrete.FanTailRoom

/-!
# Finite rigidity and the threshold theorem

For all sufficiently large widths in the window, the exact
maximum at doubling occurs precisely on the classified rows.
All densities strictly between zero and one are compared.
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


variable {I' E' : Type} [Fintype I'] [DecidableEq I'] {D' : Pattern 2 I' E'}



theorem doubling_exact (V : Type) [Fintype V] [Nontrivial V] (hd : 2 ≤ d)
    (r : widthRoom (Fintype.card V) d u) :
    let n := (Fintype.card V:ℝ)
    doubleMax V d = widthBound n d / widthBound n (2*d) ∧
    ∀ R : (Fin 2 → V) → Prop, 0 < Paths.density (uniformPair V) R →
      Paths.density (uniformPair V) R < 1 →
      (starContrast (uniformPair V) R d (2*d) = doubleMax V d ↔ widthRows R) := by
  intro n
  have t : doubleMax V d = widthBound n d / widthBound n (2*d) := by
    refine le_antisymm ?_ (double_bracket V hd).1
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    have h : 1 < n := by unfold n; exact_mod_cast (Fintype.one_lt_card (α:=V))
    obtain ⟨a,b,c,_⟩ := width_pp h
    have e := hole_density v h
    apply csSup_le
    · exact ⟨_,oneHole v,(a.trans b).trans_eq e.symm,e.trans_lt c,rfl⟩
    rintro _ ⟨R,x,y,rfl⟩
    exact (width_maximizer x y rfl hd r).1
  refine ⟨t,?_⟩
  intro R x y
  rw [t,(width_maximizer x y rfl hd r).2,width_regular_iff]

theorem doubling_rigidity {V : ℕ → Type} [∀ i, Fintype (V i)] [∀ i, Nontrivial (V i)]
    {D : ℕ → ℕ} (l : Tendsto (fun n => (Fintype.card (V n):ℝ)) atTop atTop)
    (h : ∀ᶠ n in atTop, 2 ≤ D n)
    (u : Tendsto (fun n => (D n:ℝ)/(Fintype.card (V n):ℝ)^2 - log (Fintype.card (V n)))
      atTop (𝓝 x)) :
    ∀ᶠ i in atTop, let n := (Fintype.card (V i):ℝ)
      doubleMax (V i) (D i) = widthBound n (D i) / widthBound n (2*D i) ∧
      ∀ R : (Fin 2 → V i) → Prop, 0 < Paths.density (uniformPair (V i)) R →
        Paths.density (uniformPair (V i)) R < 1 →
        (starContrast (uniformPair (V i)) R (D i) (2*D i) = doubleMax (V i) (D i) ↔
          widthRows R) := by
  filter_upwards [h,room_eventually l u] with i t ⟨_,r⟩
  exact doubling_exact (V i) t r
end FormalResearch.Discrete.Paths.Fan
