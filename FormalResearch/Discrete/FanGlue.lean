import FormalResearch.Discrete.FanDegree

/-!
# Splicing samplers on disjoint parts of a pattern

Every pin splits into two independent pins; their path prices add.
A block solved with unit loss can be restored at no additional cost.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

variable {r : ℕ}

def outer (T S : Scope r I) : Scope r I := fun j => T j \ S j
def innerPart (T S : Scope r I) : Scope r I := fun j => T j ∩ S j

omit [Fintype I] [Fintype V] in
theorem pin_cut (T S : Scope r I) (a x y : Assignment r I V) :
    pin T a (cut S x y) ↔ pin (outer T S) a x ∧ pin (innerPart T S) a y := by
  constructor
  · intro h
    constructor
    · intro j i hi
      obtain ⟨u,v⟩ := mem_sdiff.mp hi
      simpa [cut,v] using h j i u
    · intro j i hi
      obtain ⟨u,v⟩ := mem_inter.mp hi
      simpa [cut,v] using h j i u
  · rintro ⟨h,g⟩ j i hi
    unfold cut
    split
    · rename_i v
      exact g j i (mem_inter.mpr ⟨hi,v⟩)
    · rename_i v
      exact h j i (mem_sdiff.mpr ⟨hi,v⟩)

def glue (S : Scope r I) (μ ν : Law (Assignment r I V)) :=
  (μ.independent ν).map (fun z => cut S z.1 z.2)

theorem glue_mass (T S : Scope r I) (a : Assignment r I V) (μ ν : Law (Assignment r I V)) :
    (glue S μ ν).mass (pin T a) =
      μ.mass (pin (outer T S) a) * ν.mass (pin (innerPart T S) a) := by
  rw [glue,Law.mass_map,Law.independent_mass]
  conv_rhs => lhs; rw [Law.mass,Law.av]
  rw [sum_mul]
  apply sum_congr rfl
  intro x _
  by_cases b : pin (outer T S) a x <;> simp [pin_cut,b,Law.mass,Law.av]

theorem glue_prior (p : Fin r → Law V) (T S : Scope r I) (a : Assignment r I V) :
    (Paths.prior p).mass (pin T a) =
      (Paths.prior p).mass (pin (outer T S) a) * (Paths.prior p).mass (pin (innerPart T S) a) := by
  have g : ∀ x y, pin (outer T S) a (cut (innerPart T S) x y) ↔ pin (outer T S) a x := by
    intro x y
    have e (j) (i) (h : i ∈ outer T S j) : cut (innerPart T S) x y j i = x j i := by
      simp [cut,innerPart,(mem_sdiff.mp h).2]
    exact ⟨fun h j i hi => (e j i hi).symm.trans (h j i hi),
      fun h j i hi => (e j i hi).trans (h j i hi)⟩
  rw [← independent_pin p _ a _ g]
  congr 1
  funext x
  have self : cut S x x = x := by ext; simp [cut]
  simpa only [self] using propext (pin_cut T S a x x)

omit [Fintype I] in
theorem glue_price {w v u : Assignment r I ℕ} (a : ∀ j i, w j i ≤ u j i)
    (b : ∀ j i, v j i ≤ u j i) (T S : Scope r I) :
    Paths.price w (outer T S) + Paths.price v (innerPart T S) ≤ Paths.price u T := by
  rw [Paths.price,Paths.price,Paths.price,← sum_add_distrib]
  apply sum_le_sum
  intro j _
  conv_rhs => rw [← sdiff_union_inter (T j) (S j),sum_union (by
    exact Disjoint.mono_right inter_subset_right sdiff_disjoint)]
  exact Nat.add_le_add (sum_le_sum (fun i _ => a j i)) (sum_le_sum (fun i _ => b j i))

theorem glue_cap (p : Fin r → Law V) (T S : Scope r I) (z : Assignment r I V)
    {w v u : Assignment r I ℕ} (a : ∀ j i, w j i ≤ u j i) (b : ∀ j i, v j i ≤ u j i)
    {P C : ℝ} (pos : 0 < P) (one : P ≤ 1) {μ ν : Law (Assignment r I V)}
    (l : P^Paths.price w (outer T S) * μ.mass (pin (outer T S) z) ≤
      1 * (Paths.prior p).mass (pin (outer T S) z))
    (h : P^Paths.price v (innerPart T S) * ν.mass (pin (innerPart T S) z) ≤
      C * (Paths.prior p).mass (pin (innerPart T S) z)) :
    P^Paths.price u T * (glue S μ ν).mass (pin T z) ≤ C * (Paths.prior p).mass (pin T z) := by
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one pos.le one (glue_price a b T S)) (Law.mass_nonneg _ _)).trans ?_
  rw [glue_mass,pow_add,mul_mul_mul_comm,glue_prior p T S]
  rw [one_mul] at l
  exact (mul_le_mul l h (mul_nonneg (pow_nonneg pos.le _) (Law.mass_nonneg _ _))
    (Law.mass_nonneg _ _)).trans_eq (by ring)

end FormalResearch.Discrete.Paths.Fan
