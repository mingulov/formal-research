import FormalResearch.Discrete.FanMarginProfile

/-!
# Leaf words inside and outside a common neighborhood

The cost of a full pin restricted to some other row, outside the
common set, is a difference of powers. The center event factors
under the reference measure, not the candidate sampler.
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


theorem accepts_iid (β : Law V) (F : V → Prop) (J : Finset I) :
    (iid I β).mass (acceptsPin F J) = (β.mass F)^J.card := by
  let f (i : I) (z : V) := i ∈ J → F z
  refine (block_mass (fun _ => β) f).trans ?_
  rw [← prod_subset (subset_univ J) (f:=fun i => β.mass (f i)) ?_,← prod_const]
  · exact prod_congr rfl fun i hi => by simp [f,hi]
  intro i _ h
  simp [f,h,Law.mass,Law.av_const]

def escapes (J : Finset I) (H F : V → Prop) (x : I → V) :=
  acceptsPin H J x ∧ ¬acceptsPin F J x

theorem escape_iid (β : Law V) (H F : V → Prop) (J : Finset I) :
    (iid I β).mass (escapes J H F) =
      (β.mass H)^J.card - (β.mass (fun y => H y ∧ F y))^J.card := by
  rw [← accepts_iid,← accepts_iid,Law.mass,Law.mass,Law.mass,← Law.av_sub]
  apply Law.av_congr
  intro x _
  have g : acceptsPin (fun y => H y ∧ F y) J x ↔ acceptsPin H J x ∧ acceptsPin F J x :=
    ⟨fun h => ⟨fun i hi => (h i hi).1,fun i hi => (h i hi).2⟩,
      fun h i hi => ⟨h.1 i hi,h.2 i hi⟩⟩
  by_cases a : acceptsPin H J x <;> by_cases b : acceptsPin F J x <;>
    simp [escapes,g,a,b]

theorem center_prior (p : Fin 2 → Law V) (i : I) (v : V) (B : (I → V) → Prop) :
    (Paths.prior p).mass (fun z => z 1 i = v ∧ B (z 0)) = (p 1).p v * (iid I (p 0)).mass B := by
  conv_rhs => lhs; rw [← Law.mass_single,Law.mass,← iid_slot_average (p 1) i]
  rw [prior_average,mul_comm,← Law.av_scale]
  apply Law.av_congr
  intro x _
  by_cases h : x i = v <;> simp [h,sides,Law.mass,Law.av_const]
end FormalResearch.Discrete.Paths.Fan
