import FormalResearch.Discrete.FanSharp
import FormalResearch.Discrete.PathPattern

/-!
# The pointwise analogue of the path-weight budget

Use exactly the pattern, reference measure and path weights of the
entropy sampler. There is no assumption of independence under the
candidate joint law. A scope records an arbitrary set of coordinates.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

def pin {r : ℕ} (T : Scope r I) (a z : Assignment r I V) :=
  ∀ j, ∀ i, i ∈ T j → z j i = a j i

def Atomic {r : ℕ} (A : Pattern r I E) (p : Fin r → Law V) (R : (Fin r → V) → Prop) (C : ℝ) :=
  ∃ ν : Law (Assignment r I V), (∀ z, 0 < ν.p z → fits A R z) ∧
    ∀ T a, (Paths.density p R)^(Paths.price (paths A) T) * ν.mass (pin T a) ≤
      C * (Paths.prior p).mass (pin T a)

theorem slice_mass (q : Law V) (s : Finset I) (y : I → V) :
    (block (fun _ : I => q)).mass (fun z => ∀ i, i ∈ s → z i = y i) =
      ∏ i ∈ s, q.p (y i) := by
  let f (i : I) (z : V) := i ∈ s → z = y i
  have v := block_mass (fun _ : I => q) f
  refine v.trans ?_
  rw [← prod_subset (subset_univ s) (f:=fun i => q.mass (f i)) ?_]
  · apply prod_congr rfl
    intro i hi
    simp only [f,hi,true_implies,q.mass_single]
  · intro i _ h
    simp [f,h,Law.mass,q.av_const]

theorem pin_mass {r : ℕ} (p : Fin r → Law V) (T : Scope r I) (a : Assignment r I V) :
    (Paths.prior p).mass (pin T a) = ∏ j, ∏ i ∈ T j, (p j).p (a j i) := by
  let f (j : Fin r) (z : I → V) := ∀ i, i ∈ T j → z i = a j i
  refine (block_mass (fun j => block (fun _ : I => p j)) f).trans ?_
  exact prod_congr rfl fun j _ => slice_mass _ _ _

def sides {α : Type} (x y : α) (j : Fin 2) := if j = 0 then y else x

def binary (z : Fin 2 → Bool) := relation (z 1) (z 0)

theorem side_density (p q : Law Bool) :
    Paths.density (sides p q) binary = density p q relation := by
  rw [Paths.density,Law.mass,block_push,density]
  simp only [Law.mass]
  rw [Law.av_comm p q (fun x y => if relation x y then 1 else 0)]
  apply q.av_congr
  intro y _
  rw [block_push]
  apply p.av_congr
  intro x _
  change (block _).av (fun z => if relation x y then 1 else 0) = _
  rw [Law.av_const]

theorem marked_mass (p q : Law Bool) (a b : Finset I) :
    (Paths.prior (sides p q)).mass (pin (sides a b) (fun _ _ => true)) =
      (p.p true)^a.card * (q.p true)^b.card := by
  rw [pin_mass,Fin.prod_univ_two]
  simp [sides,mul_comm]

end FormalResearch.Discrete.Paths.Fan
