import FormalResearch.Discrete.FanMarginComponents

/-!
# Strict comparison for a forest at matching margins

It is enough that one component improves and none gets worse.
Component minima and the exact tensor law justify this reduction
even for joint samplers that correlate all the stars.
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


theorem compare_components {R' : (Fin 2 → V) → Prop} (g : DisjointStars D) (hp : 0 < P)
    (pl : P < 1) (e : Paths.density p R = P) (e' : Paths.density p R' = P)
    (h : ∀ j C, Atomic (crop D (children D j)) p R C →
      ∃ c, Atomic (crop D (children D j)) p R' c ∧ c ≤ C ∧ (j=i → c < C)) :
    ∃ C, Atomic D p R' C ∧ ¬Atomic D p R C := by
  obtain ⟨b,t,u⟩ := instance_tensor g hp pl e
  choose v w using fun j => h j (b j) ((t _ _).mpr le_rfl)
  refine ⟨_,atomic_paste g hp pl e' (fun j => (w j).1),?_⟩
  intro z
  exact (prod_lt_prod (fun j _ => zero_lt_one.trans_le (cap_ge_one (w j).1))
    (fun j _ => (w j).2.1) ⟨i,mem_univ _,(w i).2.2 rfl⟩).not_ge ((u _).mp z)

theorem margin_gap (h : DisjointStars D) (hi : 2 ≤ (children D i).card) (pl : P < 1)
    (r : Room (children D i).card P q (universalShare P q))
    (g : MarginRoom P (universalShare P q) τ) (s : SlotRoom (P*q) u)
    (k : ∀ j, 2 ≤ (children D j).card → universalShare P q + P*q^(children D j).card < P →
      MarginSpare (children D j).card P q (universalShare P q) τ) :
    let p := sides (earlySix g) (lateSix s)
    ∃ C, Atomic D p (predicateSix spreadSix) C ∧ ¬Atomic D p (predicateSix blockSix) C := by
  intro p
  obtain ⟨n,l,an,b,v,z⟩ := r
  obtain ⟨e,e',a⟩ := matched_six g s v
  apply compare_components (i:=i) h g.1 pl e e'
  intro j C c
  by_cases t : 2 ≤ (children D j).card ∧ universalShare P q + P*q^(children D j).card < P
  · have w : Room (children D j).card P q (universalShare P q) := ⟨n,l,an,b,v,t.2⟩
    obtain ⟨c',y,d⟩ := margin_improves (branch_rect h (card_pos.mp (by omega))) t.1 pl w g s
      (k j t.1 t.2) c
    exact ⟨_,y,d.le,fun _ => d⟩
  have y := each_star h g.1 pl e' j
  have f : orValue (children D j).card P q = 1 := by
    by_cases w : 2 ≤ (children D j).card
    · exact margin_unit g.1 n b (le_of_not_gt (fun z => t ⟨w,z⟩))
    simp [orValue,w]
  rw [two_degree_floor g.1 pl e' a l.le,f,inv_one] at y
  exact ⟨1,y,cap_ge_one c,fun eq => False.elim (t (eq.symm ▸ And.intro hi z))⟩
end FormalResearch.Discrete.Paths.Fan
