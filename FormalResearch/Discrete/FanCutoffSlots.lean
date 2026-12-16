import FormalResearch.Discrete.FanCutoffExact

/-!
# Exact rectangular residual via uninterrupted cyclic placement
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {e l s t r u m c x y : ℕ} {F G : Finset (ℕ × ℕ)}

def cutRows (F : Finset (ℕ × ℕ)) (x : ℕ) := (F.filter (fun z => z.1=x)).card
def cutCols (F : Finset (ℕ × ℕ)) (y : ℕ) := (F.filter (fun z => z.2=y)).card

/-- Fill complete rows of length r in order, cycling the column
continuously. There is no divisibility assumption on either dimension. -/
def cutSlots (k m r c : ℕ) : Finset (ℕ × ℕ) :=
  (range (min (k*r) (m*c))).image (fun i => (i/r,i%m))

theorem cut_token (p : 0 < r) (l : r ≤ m)
    (b : x/r = y/r) (v : x%m = y%m) : x=y := by
  have a := Nat.div_add_mod x r
  rw [b] at a
  have h := Nat.div_add_mod y r
  have i := Nat.mod_lt x p
  have j := Nat.mod_lt y p
  have d := Nat.div_add_mod x m
  rw [v] at d
  have f := Nat.div_add_mod y m
  rcases lt_trichotomy (x/m) (y/m) with g|g|g
  · have u := Nat.mul_le_mul_left m (show x/m+1 ≤ y/m by omega)
    rw [mul_add,mul_one] at u
    omega
  · rw [g] at d
    omega
  have u := Nat.mul_le_mul_left m (show y/m+1 ≤ x/m by omega)
  rw [mul_add,mul_one] at u
  omega

theorem cut_slots_card (k c : ℕ) (l : r ≤ m) :
    (cutSlots k m r c).card = min (k*r) (m*c) := by
  by_cases h : r=0
  · simp [cutSlots,h]
  rw [cutSlots,card_image_of_injOn,card_range]
  intro i _ j _ u
  exact cut_token (by omega) l (congrArg Prod.fst u) (congrArg Prod.snd u)

theorem cut_slots_mem (w : (x,y) ∈ cutSlots k m r c) : x<k ∧ y<m := by
  obtain ⟨i,v,b⟩ := mem_image.mp w
  have e := lt_min_iff.mp (mem_range.mp v)
  have f : 0 < r := Nat.pos_of_mul_pos_left (Nat.zero_le i |>.trans_lt e.1)
  have g : 0 < m := Nat.pos_of_mul_pos_right (Nat.zero_le i |>.trans_lt e.2)
  obtain ⟨a,u⟩ := Prod.mk.inj b
  rw [← a,← u]
  exact ⟨(Nat.div_lt_iff_lt_mul f).mpr e.1,Nat.mod_lt i g⟩

theorem cut_slots_rows (k m r c x : ℕ) : cutRows (cutSlots k m r c) x ≤ r := by
  rw [cutRows,cutSlots,filter_image]
  refine card_image_le.trans ?_
  have g : ∀ i ∈ (range (min (k*r) (m*c))).filter (fun i => i/r=x), i%r ∈ range r := by
    intro i h
    have z := lt_min_iff.mp (mem_range.mp (mem_filter.mp h).1)
    exact mem_range.mpr (Nat.mod_lt i (Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) z.1)))
  refine le_trans (card_le_card_of_injOn (fun i => i%r) g ?_) (card_range r).le
  intro i h j v w
  have b := (mem_filter.mp h).2.trans (mem_filter.mp v).2.symm
  have t := Nat.div_add_mod i r
  dsimp at b w
  rw [b,w] at t
  exact t.symm.trans (Nat.div_add_mod j r)

theorem cut_slots_cols (k m r c y : ℕ) : cutCols (cutSlots k m r c) y ≤ c := by
  rw [cutCols,cutSlots,filter_image]
  refine card_image_le.trans ?_
  have g : ∀ i ∈ (range (min (k*r) (m*c))).filter (fun i => i%m=y), i/m ∈ range c := by
    intro i h
    have z := lt_min_iff.mp (mem_range.mp (mem_filter.mp h).1)
    have f : 0 < m := Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) z.2)
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul f).mpr ((mul_comm m c) ▸ z.2))
  refine le_trans (card_le_card_of_injOn (fun i => i/m) g ?_) (card_range c).le
  intro i h j v w
  have b := (mem_filter.mp h).2.trans (mem_filter.mp v).2.symm
  have t := Nat.div_add_mod i m
  dsimp at b w
  rw [b,w] at t
  exact t.symm.trans (Nat.div_add_mod j m)

end FormalResearch.Discrete.Paths.Fan
