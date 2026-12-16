import FormalResearch.Discrete.FanDuoMaximum

/-!
# The exact two-letter comparison at every finite degree pair

The polynomial optimum is a supremum only. A fixed two-letter
support approaches it as density tends to zero, while every
positive-density law is strictly below.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k h : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P q x y u : ℝ}

theorem duo_target (hd : 2 ≤ d) (p : 0 < q) (l : q < 1) :
    wideTarget 0 q q d = duoCurve d q := by
  have j := boundary_le d p.le l.le
  rw [boundaryFactor,if_pos hd] at j
  rw [wideTarget,Nat.cast_zero,zero_mul,add_zero,min_eq_right j,duoCurve]

theorem duo_lower (hd : 2 ≤ d) (hk : d < k) (p : 0 < q) (l : q < 1)
    (v : x < duoRatio d k q) : WideWitness 0 d k x := by
  apply wide_trial hd hk p le_rfl l
  rw [duo_target hd p l,duo_target (hd.trans hk.le) p l]
  exact (lt_div_iff₀ (duo_pos _ p.le l.le)).mp v

theorem duo_exact (hd : 2 ≤ d) (hk : d < k) (s : DuoRoot d k q) :
    weightedPeak 2 d k = duoRatio d k q ∧
    (∀ x, WideWitness 0 d k x ↔ x < duoRatio d k q) ∧
    (∀ x ∈ weightedResponses 2 d k, x < duoRatio d k q) := by
  have w : ∀ x ∈ weightedResponses 2 d k, x < duoRatio d k q := by
    rintro _ ⟨V,_,p,R,c,a,b,rfl⟩
    exact duo_upper hd hk s a b rfl c.le
  have t : ∀ x, WideWitness 0 d k x ↔ x < duoRatio d k q := by
    intro x
    refine ⟨?_,duo_lower hd hk s.pos s.small⟩
    intro f
    obtain ⟨y,r,l⟩ := weighted_mem f
    exact l.trans (w _ r)
  refine ⟨le_antisymm ?_ ?_,t,w⟩
  · obtain ⟨y,r,_⟩ := weighted_mem (wide_trivial 0 hd hk zero_lt_one)
    exact csSup_le ⟨y,r⟩ fun z b => (w z b).le
  by_contra! h
  obtain ⟨y,r,l⟩ := weighted_mem ((t _).mpr h)
  exact l.not_ge (le_csSup (weighted_ceiling 2 hd hk) r)

end FormalResearch.Discrete.Paths.Fan
