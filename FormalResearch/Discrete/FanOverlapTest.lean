import FormalResearch.Discrete.FanOverlapEvents

/-!
# A ternary obstruction reads both widths and their overlap
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b t k n : ℕ} {P Q C K δ θ x m : ℝ}

/-- Letter 0 is shared, 1 accepts only low, and 2 only high.
Column 0 means high. Columns 1 and 2 both mean low. -/
def overlapRel (z : Fin 2 → Fin 3) :=
  if z 0 = 0 then z 1 ≠ 1 else z 1 ≠ 2

theorem overlap_cover {p : Fin 2 → Law (Fin 3)} (hp : 0 < P)
    (e : Paths.density p overlapRel = P) (h : Atomic A p overlapRel C) (i j : I) :
    1 ≤ C * ((p 0).p 0 / P^(parents A i).card +
      ((p 1).mass (fun v => v ≠ 2) / P)^(parents A j).card +
      ((p 1).mass (fun v => v = 0) / P)^(parents A i ∩ parents A j).card) := by
  have pl : P ≤ 1 := e ▸ Law.mass_one (block p) overlapRel
  obtain ⟨ν,f,g⟩ := h
  have u : overlapPins A p ν P C := by rw [← e]; exact g
  rw [mul_add,mul_add]
  refine le_trans ?_ (add_le_add (add_le_add (overlap_right u hp i 0)
    (overlap_left u hp pl (parents A j) (fun v => v ≠ 2)))
    (overlap_left u hp pl (parents A i ∩ parents A j) (fun v => v = 0)))
  apply overlap_three
  intro z hz
  have v := f z hz
  rw [← scan_parents] at v
  by_cases r : z 0 i = 0
  · exact Or.inl r
  right
  by_cases s : z 0 j = 0
  · right
    intro k hk
    have b : z 1 k ≠ 1 := by
      simpa [hit,overlapRel,sides,s] using v k j (mem_inter.mp hk).2
    have a : z 1 k ≠ 2 := by
      simpa [hit,overlapRel,sides,r] using v k i (mem_inter.mp hk).1
    omega
  left
  intro k hk
  simpa [hit,overlapRel,sides,s] using v k j hk

variable {L H β : ℝ}

def overlapEarlier (L H : ℝ) (l : L ≤ 1) (h : H ≤ 1) (o : 1 ≤ L+H) :
    Law (Fin 3) where
  p i := if i = 0 then L+H-1 else if i = 1 then 1-H else 1-L
  nn i := by split_ifs <;> linarith only [l,h,o]
  total := by norm_num [Fin.sum_univ_succ,show (2:Fin 3) ≠ 1 by decide]; ring

def overlapLater (β : ℝ) (n : 0 ≤ β) (b : β ≤ 1) : Law (Fin 3) where
  p i := if i = 0 then β else if i = 1 then 1-β else 0
  nn i := by split_ifs <;> linarith only [n,b]
  total := by norm_num [Fin.sum_univ_succ,show (2:Fin 3) ≠ 1 by decide]

theorem overlap_test (h : Universal A C) (i j : I) (hp : 0 < P)
    (l : L ≤ 1) (u : H ≤ 1) (o : 1 ≤ L+H) (n : 0 ≤ β) (b : β ≤ 1)
    (e : (1-β)*L+β*H = P) :
    1 ≤ C * (β / P^(parents A i).card + (L/P)^(parents A j).card +
      ((L+H-1)/P)^(parents A i ∩ parents A j).card) := by
  let p := sides (overlapEarlier L H l u o) (overlapLater β n b)
  have v : Paths.density p overlapRel = P := by
    rw [← (brush_means p overlapRel).2,← e]
    norm_num [p,brushCol,brushMark,Law.av,overlapRel,overlapLater,overlapEarlier,sides,
      show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide,Fin.sum_univ_succ,show (2:Fin 3) ≠ 1 by decide]
    ring
  have m := overlap_cover hp v (h _ _ (v.symm ▸ hp)) i j
  have a : (p 1).mass (fun v => v ≠ 2) = L := by
    norm_num [p,Law.mass,Law.av,overlapEarlier,sides,Fin.sum_univ_succ,
      show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide]
  rw [a,Law.mass_single] at m
  exact m

end FormalResearch.Discrete.Paths.Fan
