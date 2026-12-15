import FormalResearch.Discrete.FanMoment

/-!
# Independent reverse stars

Measure the simultaneous success of all stars by conditioning on
all later vertices, then grouping the disjoint earlier slots.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

def Split (U : I → Finset I) := (↑(univ : Finset I) : Set I).PairwiseDisjoint U

def scan (U : I → Finset I) (R : (Fin 2 → V) → Prop) (z : Assignment 2 I V) :=
  ∀ i j, i ∈ U j → R (sides (z 1 i) (z 0 j))

def column (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (y : V) :=
  (p 1).mass (fun x => R (sides x y))

theorem column_mean (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) :
    (p 0).av (column p R) = Paths.density p R := by
  rw [Paths.density,Law.mass,block_push]
  apply Law.av_congr
  intro y _
  rw [block_push]
  apply Law.av_congr
  intro x _
  have g (a : Fin 0 → V) : push y (push x a) = sides x y := by
    funext j
    fin_cases j <;> rfl
  simp only [g,Law.av_const]

theorem scan_inside {U : I → Finset I} (d : Split U)
    (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) (b : I → V) :
    (block (fun _ : I => p 1)).mass
      (fun a => ∀ i j, i ∈ U j → R (sides (a i) (b j))) =
    ∏ j, (column p R (b j))^(U j).card := by
  let f (i : I) (x : V) := ∀ j, i ∈ U j → R (sides x (b j))
  refine (block_mass (fun _ : I => p 1) f).trans ?_
  rw [← prod_subset (subset_univ (univ.biUnion U)) ?_,prod_biUnion d]
  · apply prod_congr rfl
    intro j _
    rw [← prod_const]
    apply prod_congr rfl
    intro i hi
    have e : f i = (fun x => R (sides x (b j))) := by
      funext x
      exact propext ⟨fun h => h j hi,fun h k hk => by
        have g : k = j := by
          by_contra v
          exact disjoint_left.mp (d (mem_univ k) (mem_univ j) v) hk hi
        rwa [g]⟩
    rw [e]
    rfl
  · intro i _ h
    have e : ∀ j, i ∉ U j := fun j hi => h (mem_biUnion.mpr ⟨j,mem_univ _,hi⟩)
    simp [f,e,Law.mass,Law.av_const]

theorem scan_mass {U : I → Finset I} (d : Split U)
    (p : Fin 2 → Law V) (R : (Fin 2 → V) → Prop) :
    (Paths.prior p).mass (scan U R) = ∏ j, moment (p 0) (column p R) (U j).card := by
  rw [Paths.prior,Law.mass,block_push]
  refine Eq.trans ?_ (block_av (fun _ : I => p 0) (fun j y => column p R y ^ (U j).card))
  apply Law.av_congr
  intro b _
  rw [block_push]
  refine Eq.trans ?_ (scan_inside d p R b)
  apply Law.av_congr
  intro a _
  have w (z : Assignment 0 I V) :
      scan U R (push b (push a z)) ↔ ∀ i j, i ∈ U j → R (sides (a i) (b j)) := Iff.rfl
  simp only [w,Law.av_const]
  split <;> simp_all only

end FormalResearch.Discrete.Paths.Fan
