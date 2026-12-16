import FormalResearch.Discrete.FanMarginDegree

/-!
# Positive same-density margins and the convexity gap

A special row with two escaping slots costs strictly less mixed
mass outside the common word set than two single-slot rows.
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


theorem matched_six (g : MarginRoom P a τ) (s : SlotRoom b u) (k : a+(1-a)*b = P) :
    let p := sides (earlySix g) (lateSix s)
    Paths.density p (predicateSix blockSix) = P ∧
    Paths.density p (predicateSix spreadSix) = P ∧ TwoDegrees p (predicateSix spreadSix) b := by
  intro p
  obtain ⟨r,z⟩ := equal_rows s (earlySix g)
  have f : (earlySix g).av (fun j => if j=0 then (1:ℝ) else b) = P := by
    simp +decide [earlySix,Law.av,Fin.sum_univ_six,sixWeights]
    linarith only [k]
  rw [← row_mean,← row_mean]
  change (earlySix g).av (rowMass p (predicateSix blockSix)) = P ∧
    (earlySix g).av (rowMass p (predicateSix spreadSix)) = P ∧ _
  refine ⟨?_,?_,?_⟩
  · rw [r,z]; exact f
  · rw [z]; exact f
  intro i _
  rw [z]
  by_cases h : i = 0 <;> simp [h]

theorem slots_exist (bp : 0 < b) (bl : b < 1) : ∃ u : ℝ, SlotRoom b u := by
  refine ⟨min b (1-b) / 3,div_pos (lt_min bp (sub_pos.mpr bl)) (by norm_num),?_,?_⟩
  · linarith only [min_le_left b (1-b),bp]
  · linarith only [min_le_right b (1-b),bl]

theorem two_slots (hd : 2 ≤ d) (hp : 0 < P) (s : SlotRoom (P*q) u) :
    q^d - ((P*q-2*u)/P)^d < 2*(q^d - ((P*q-u)/P)^d) := by
  obtain ⟨un,h,_⟩ := s
  have n := div_pos (sub_pos.mpr h) hp
  have z : (P*q-2*u)/P < q := (div_lt_iff₀ hp).mpr (by linarith)
  have v := (strictConvexOn_pow hd).2 (Set.mem_Ici.mpr n.le)
    (Set.mem_Ici.mpr (n.trans z).le) z.ne (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  simp only [smul_eq_mul] at v
  rw [show 1/2*((P*q-2*u)/P) + 1/2*q = (P*q-u)/P by field_simp; ring] at v
  linarith only [v]
end FormalResearch.Discrete.Paths.Fan
