import FormalResearch.Discrete.FanUpper

/-!
# Tensorization on disjoint stars

Each component has one center and d leaves, and all components use
the same relation and independent product reference. No independence
is required of a competing sampler.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

abbrev Forest (t d : ℕ) (X Y : Type) := Fin t → Cell d X Y

def covers (A : Fin t → Query d) (a z : Forest t d X Y) :=
  ∀ j, cylinder (A j) (a j) (z j)

def budget (A : Fin t → Query d) := ∑ j, price (A j)
def base (t d : ℕ) (p : Law X) (q : Law Y) := block (fun _ : Fin t => prior d p q)

/-- A single law supported on the satisfying set must obey all pointwise
cylinder caps simultaneously. The product reference permits zero masses. -/
def Feasible (t d : ℕ) (p : Law X) (q : Law Y) (R : X → Y → Prop) (C : ℝ) :=
  ∃ ν : Law (Forest t d X Y), (∀ z, 0 < ν.p z → ∀ j, valid R (z j)) ∧
    ∀ (A : Fin t → Query d) (a : Forest t d X Y),
      (density p q R)^(budget A) * ν.mass (covers A a) ≤ C * (base t d p q).mass (covers A a)

def Uniform (t d : ℕ) (C : ℝ) :=
  ∀ {U V : Type} [Fintype U] [Fintype V] (p : Law U) (q : Law V) (R : U → V → Prop),
    0 < density p q R → Feasible t d p q R C

theorem cover_mass (ν : Law (Cell d X Y)) (A : Fin t → Query d) (a : Forest t d X Y) :
    (block (fun _ : Fin t => ν)).mass (covers A a) =
      ∏ j, ν.mass (cylinder (A j) (a j)) :=
  block_mass _ (fun j => cylinder (A j) (a j))

theorem tensorize {p : Law X} {q : Law Y} {R : X → Y → Prop} (hp : 0 < density p q R)
    {ν : Law (Cell d X Y)} {C : ℝ} (g : ∀ z, 0 < ν.p z → valid R z)
    (c : Caps p q R C ν) (t : ℕ) : Feasible t d p q R (C^t) := by
  refine ⟨block (fun _ : Fin t => ν),fun z h j => g _ (block_support h j),?_⟩
  intro A a
  rw [cover_mass,base,cover_mass,budget,← Finset.prod_pow_eq_pow_sum]
  have z : C^t = ∏ _j : Fin t, C := by simp
  rw [z,← prod_mul_distrib,← prod_mul_distrib]
  exact prod_le_prod (fun j _ => mul_nonneg (pow_nonneg hp.le _) (Law.mass_nonneg _ _))
    (fun j _ => c _ _)

theorem upper (t : ℕ) (h : 2 ≤ d) : Uniform t d (loss d ^ t) := by
  intro U V _ _ p q R hp
  exact tensorize hp (sample_valid h hp) (sample_caps h hp) t

theorem increase {C D : ℝ} (g : Uniform t d C) (h : C ≤ D) : Uniform t d D := by
  intro U V _ _ p q R hp
  obtain ⟨ν,a,b⟩ := g p q R hp
  exact ⟨ν,a,fun A z => (b A z).trans (mul_le_mul_of_nonneg_right h (Law.mass_nonneg _ _))⟩

end FormalResearch.Discrete.Paths.Fan
