import FormalResearch.Discrete.FanTailTable

/-!
# Exact tail oscillation at fixed width

For n≥2 the least upper bound over all nontrivial n×n
relations and all degree pairs at least d is explicit.
One common table works simultaneously for the whole tail.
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



theorem hole_contrast [Nonempty V] (v : V) (h : 1 < (Fintype.card V:ℝ))
    (hd : 2 ≤ d) (hk : 2 ≤ k) :
    starContrast (uniformPair V) (oneHole v) d k =
      widthBound (Fintype.card V) d / widthBound (Fintype.card V) k := by
  have t := zero_lt_one.trans_le (width_range h.le).2.2
  have y := zero_lt_one.trans_le (widthBound_one h.le d)
  have z := zero_lt_one.trans_le (widthBound_one h.le k)
  rw [starContrast,hole_price v h hd,hole_price v h hk]
  field_simp

theorem width_limit (h : 1 ≤ x) : Tendsto (widthBound x) atTop (𝓝 1) := by
  obtain ⟨u,v,w⟩ := width_range h
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one u v
  have g := (tendsto_const_nhds (x:=widthTop x)).min
    ((tendsto_const_nhds (x:=(1:ℝ))).add (t.const_mul (x-1)))
  unfold widthBound
  simpa only [mul_zero,add_zero,min_eq_right w] using g

theorem hole_limit [Nonempty V] (v : V) (h : 1 < (Fintype.card V:ℝ)) (hd : 2 ≤ d) :
    Tendsto (starContrast (uniformPair V) (oneHole v) d) atTop
      (𝓝 (widthBound (Fintype.card V) d)) := by
  have t := (tendsto_const_nhds (x:=widthBound (Fintype.card V) d)).div
    (width_limit h.le) one_ne_zero
  rw [div_one] at t
  exact t.congr' ((eventually_ge_atTop 2).mono fun _ e => (hole_contrast v h hd e).symm)

def widthResponses (V : Type) [Fintype V] [Nonempty V] (d : ℕ) : Set ℝ :=
  {z | ∃ (R : (Fin 2 → V) → Prop) (j k : ℕ), d ≤ j ∧ d ≤ k ∧
    0 < Paths.density (uniformPair V) R ∧ Paths.density (uniformPair V) R < 1 ∧
    starContrast (uniformPair V) R j k = z}

theorem width_exact (V : Type) [Fintype V] [Nontrivial V] (hd : 2 ≤ d) :
    IsLUB (widthResponses V d) (widthBound (Fintype.card V) d) := by
  have h : 1 < (Fintype.card V:ℝ) := by exact_mod_cast (Fintype.one_lt_card (α:=V))
  constructor
  · rintro _ ⟨R,j,k,u,t,a,b,rfl⟩
    refine (width_upper (hd.trans u) (hd.trans t) a b rfl).trans ?_
    have g := width_range h.le
    exact min_le_min_left _ (add_le_add_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one g.1 g.2.1.le u)
          (sub_nonneg.mpr h.le)) _)
  intro B b
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  obtain ⟨t,u,y,_⟩ := width_pp h
  have c := hole_density v h
  apply le_of_tendsto (hole_limit v h hd)
  exact (eventually_ge_atTop d).mono fun k z => b (show _ ∈ widthResponses V d from
    ⟨oneHole v,d,k,le_rfl,z,(t.trans u).trans_eq c.symm,c.trans_lt y,rfl⟩)
end FormalResearch.Discrete.Paths.Fan
