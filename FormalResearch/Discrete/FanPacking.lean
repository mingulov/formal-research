import FormalResearch.Discrete.FanAtomic

/-!
# Packing disjoint two-leaf stars inside any bipartite pattern

Extra constraints may only restrict the sampler. The price of a
leaf still comes from the full pattern and may exceed one.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

structure Packing (A : Pattern 2 I E) (t d : ℕ) where
  root : Fin t → I
  tip : Fin t × Bool → I
  roots : Function.Injective root
  tips : Function.Injective tip
  touch : ∀ i j, ∃ e, A 1 e = root i ∧ A 0 e = tip (i,j)
  first : ∀ i, paths A 1 (root i) = 1
  bound : ∀ i, paths A 0 (tip i) ≤ d

variable {A : Pattern 2 I E}

def chosen (f : Fin t → Bool) (b : Bool) := univ.filter (fun j => f j = b)

def roots (w : Packing A t d) (f : Fin t → Bool) :=
  (chosen f true).image w.root

def tips (w : Packing A t d) (f : Fin t → Bool) :=
  ((chosen f false) ×ˢ (univ : Finset Bool)).image w.tip

def test (w : Packing A t d) (f : Fin t → Bool) :=
  pin (sides (roots w f) (tips w f)) (fun _ _ => true)

theorem roots_size (w : Packing A t d) (f : Fin t → Bool) :
    (roots w f).card = (chosen f true).card := card_image_of_injective _ w.roots

theorem tips_size (w : Packing A t d) (f : Fin t → Bool) :
    (tips w f).card = (chosen f false).card * 2 := by
  rw [tips,card_image_of_injective _ w.tips,card_product,card_univ,Fintype.card_bool]

theorem test_price (w : Packing A t d) (f : Fin t → Bool) :
    Paths.price (paths A) (sides (roots w f) (tips w f)) ≤
      (roots w f).card + d*(tips w f).card := by
  have m : (∑ i ∈ roots w f, paths A 1 i) = (roots w f).card := by
    rw [roots,sum_image w.roots.injOn,card_image_of_injective _ w.roots]
    simp [w.first]
  have n : (∑ i ∈ tips w f, paths A 0 i) ≤ d*(tips w f).card := by
    calc
      _ ≤ ∑ _i ∈ tips w f, d := sum_le_sum fun i hi => by
        obtain ⟨j,_,rfl⟩ := mem_image.mp hi
        exact w.bound j
      _ = _ := by simp [Nat.mul_comm]
  rw [Paths.price,Fin.sum_univ_two]
  change (∑ i ∈ tips w f, paths A 0 i) + (∑ i ∈ roots w f, paths A 1 i) ≤ _
  rw [m,Nat.add_comm]
  exact Nat.add_le_add_left n _

theorem test_covers (w : Packing A t d) (z : Assignment 2 I Bool)
    (ok : fits A binary z) : ∃ f, test w f z := by
  let f (i : Fin t) := z 1 (w.root i)
  refine ⟨f,?_⟩
  intro j u hu
  fin_cases j
  · change u ∈ tips w f at hu
    obtain ⟨⟨i,b⟩,h,rfl⟩ := mem_image.mp hu
    have e : f i = false := (mem_filter.mp (mem_product.mp h).1).2
    obtain ⟨a,g,k⟩ := w.touch i b
    have t : z 1 (A 1 a) = true ∨ z 0 (A 0 a) = true := ok a
    rw [g,k] at t
    exact t.resolve_left (by change f i ≠ true; simp [e])
  · change u ∈ roots w f at hu
    obtain ⟨i,h,rfl⟩ := mem_image.mp hu
    exact (mem_filter.mp h).2

theorem packing_cover (w : Packing A t d) (ν : Law (Assignment 2 I Bool))
    (ok : ∀ z, 0 < ν.p z → fits A binary z) :
    1 ≤ ∑ f, ν.mass (test w f) := by
  refine le_trans ?_ (ν.mass_any (test w))
  apply le_of_eq
  conv_lhs => rw [← ν.av_const 1]
  apply ν.av_congr
  intro z hz
  simp [test_covers w z (ok z hz)]

end FormalResearch.Discrete.Paths.Fan
