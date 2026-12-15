import FormalResearch.Discrete.FanTailDouble

/-!
# All maximally loaded row profiles

The high-mass test uses only one count at the extremal
density. The positions of the missing entries on low rows
are immaterial.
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



def widthRegular (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (n : ℝ) :=
  Paths.density p R = widthP n ∧ surviving p R (widthP n) = 1/n

theorem regular_mass [Nonempty V] (h : 1 < (Fintype.card V:ℝ))
    (v : widthRegular (uniformPair V) R (Fintype.card V)) (hd : 2 ≤ d) :
    starMass d (uniformPair V) R = widthBound (Fintype.card V) d / widthTop (Fintype.card V) := by
  let n := (Fintype.card V:ℝ)
  let p := uniformPair V
  let P := widthP n
  let q := widthQ n
  obtain ⟨a,b,c,u⟩ := width_pp h
  have hp := a.trans b
  have e : Paths.density p R = P := v.1
  have t : surviving p R P = 1/n := v.2
  have w : P * starMass d p R ≤ min P (1/n + (1-1/n)*q^d) := by
    have j := (tail_envelope hd hp c e (q:=q) (fun i y => (width_low hp c e i y).2)).2
    rwa [t] at j
  have f : remainingPoint P (surviving p R P) = widthQ (Fintype.card V) := by rw [t]; exact (width_parameters h).1.symm
  have g : orValue d P q ≤ starMass d p R := by
    let G (i y : V) := hit R y i
    have j := premium_prepaid (β:=p 0) (G:=G) (w:=p 1)
      (J:=children (starCopies 1 d) (.inl 0)) (by rw [copies_active]; exact hd) hp c
      ((row_mean p R).trans e) (show surviving p R P < P by rwa [t])
    rw [copies_active] at j
    have l := width_range h.le
    apply inverse_feasible (orValue_pos _ hp c l.1 l.2.1.le)
    apply star_prepaid (Fan.one_copy (by omega)) hp c _ e
    · rw [← f]
      exact j
    exact orValue_pos _ hp c l.1 l.2.1.le
  rw [← width_value h hd]
  refine le_antisymm (le_of_mul_le_mul_left ?_ hp) g
  refine w.trans_eq ?_
  have j := remaining_cap hd hp c a.le b
  rw [← (width_parameters h).1,min_eq_left u] at j
  exact j.symm

theorem regular_contrast [Nonempty V] (h : 1 < (Fintype.card V:ℝ))
    (v : widthRegular (uniformPair V) R (Fintype.card V)) (hd : 2 ≤ d) (hk : 2 ≤ k) :
    starContrast (uniformPair V) R d k =
      widthBound (Fintype.card V) d / widthBound (Fintype.card V) k := by
  obtain ⟨a,b,c,_⟩ := width_pp h
  rw [contrast_retained hd hk (a.trans b) c v.1,regular_mass h v hd,regular_mass h v hk]
  exact div_div_div_cancel_right₀ (zero_lt_one.trans_le (width_range h.le).2.2).ne' _ _
end FormalResearch.Discrete.Paths.Fan
