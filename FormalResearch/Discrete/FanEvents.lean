import FormalResearch.Discrete.FanClip

/-!
# Pointwise bounds on every marginal of a star

A query fixes an arbitrary subset of leaves and optionally the center.
All coordinates have direct path weight one, since the center comes first.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

abbrev Cell (d : ℕ) (X Y : Type) := X × (Fin d → Y)
abbrev Query (d : ℕ) := Bool × Finset (Fin d)

def price (A : Query d) := (if A.1 then 1 else 0) + A.2.card
def center (b : Bool) (x y : X) := b = true → x = y
def leaves (s : Finset (Fin d)) (y z : Fin d → Y) := ∀ i, i ∈ s → z i = y i

def cylinder (A : Query d) (a z : Cell d X Y) :=
  center A.1 z.1 a.1 ∧ leaves A.2 a.2 z.2

def valid (R : X → Y → Prop) (z : Cell d X Y) := ∀ i, R z.1 (z.2 i)

def density (p : Law X) (q : Law Y) (R : X → Y → Prop) := p.av fun x => q.mass (R x)

def prior (d : ℕ) (p : Law X) (q : Law Y) : Law (Cell d X Y) :=
  p.independent (block fun _ : Fin d => q)

def Caps (p : Law X) (q : Law Y) (R : X → Y → Prop) (C : ℝ)
    (ν : Law (Cell d X Y)) :=
  ∀ (A : Query d) (a : Cell d X Y),
    (density p q R)^(price A) * ν.mass (cylinder A a) ≤ C * (prior d p q).mass (cylinder A a)

theorem density_eq (p : Law X) (q : Law Y) (R : X → Y → Prop) :
    density p q R = (p.independent q).mass (fun z => R z.1 z.2) :=
  (p.independent_mass q (fun z => R z.1 z.2)).symm

theorem leaf_mass (q : Law Y) (s : Finset (Fin d)) (y : Fin d → Y) :
    (block (fun _ : Fin d => q)).mass (leaves s y) = ∏ i ∈ s, q.p (y i) := by
  let f (i : Fin d) (z : Y) := i ∈ s → z = y i
  have v := block_mass (fun _ : Fin d => q) f
  refine v.trans ?_
  rw [← prod_subset (subset_univ s) (f:=fun i => q.mass (f i)) ?_]
  · apply prod_congr rfl
    intro i hi
    simp only [f,hi,true_implies,q.mass_single]
  · intro i _ h
    simp [f,h,Law.mass,q.av_const]

theorem leaf_restrict (q : Law Y) {B : Y → Prop} (hq : 0 < q.mass B)
    (s : Finset (Fin d)) (y : Fin d → Y) :
    (q.mass B)^s.card * (block (fun _ : Fin d => restrictLaw q B)).mass (leaves s y) ≤
      (block (fun _ : Fin d => q)).mass (leaves s y) := by
  rw [leaf_mass,leaf_mass,← prod_const,← prod_mul_distrib]
  exact prod_le_prod (fun i _ => mul_nonneg hq.le ((restrictLaw q B).nn _))
    (fun i _ => by rw [mul_comm]; exact restrict_bound hq _)

theorem draw_cylinder (p : Law X) (w : X → Law (Fin d → Y)) (A : Query d)
    (a : Cell d X Y) :
    (draw p w).mass (cylinder A a) =
      p.av (fun x => if center A.1 x a.1 then (w x).mass (leaves A.2 a.2) else 0) := by
  rw [Law.mass,draw_av]
  apply p.av_congr
  intro x _
  by_cases h : center A.1 x a.1
  · simp [cylinder,h,Law.mass]
  · simp [cylinder,h,Law.av_const]

theorem prior_cylinder (p : Law X) (q : Law Y) (A : Query d) (a : Cell d X Y) :
    (prior d p q).mass (cylinder A a) =
      p.av (fun x => if center A.1 x a.1 then
        (block (fun _ : Fin d => q)).mass (leaves A.2 a.2) else 0) :=
  draw_cylinder p (fun _ => block fun _ => q) A a

end FormalResearch.Discrete.Paths.Fan
