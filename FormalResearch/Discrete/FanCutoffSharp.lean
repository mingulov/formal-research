import FormalResearch.Discrete.FanCutoffMinimum

/-!
# The obstruction exists at every even size from the cutoff on
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {e l s t r u : ℕ}

/-! ### One excess cell, one oversized column and paired low-column slots -/
section Matrix

variable {m : ℕ} [NeZero m]

def cutBad (x : GameLetter m) : Prop := x.1 = false ∨ x.2 = 0

/-- The exceptional column accepts the entire deficient class.
A normal column accepts all other rows plus the indicated slot. -/
def cutMatrix (m : ℕ) [NeZero m] (z : Fin 2 → GameLetter m) :=
  if z 0 = (true,0) then cutBad (z 1)
  else ¬cutBad (z 1) ∨ z 1 = (false,(z 0).2)

theorem cut_matrix_cols (y : GameLetter m) :
    cutCol (cutMatrix m) y = m + if y=(true,0) then 1 else 0 := by
  have eq (F : GameLetter m → Prop) :
      (univ.filter F).card = ∑ i, if F i then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
  rw [cutCol,eq,Fintype.sum_prod_type,Fintype.sum_bool]
  by_cases h : y=(true,0)
  · simp [cutMatrix,sides,cutBad,h,add_comm]
  have t : (∑ j : Fin m, if j=0 then 0 else (1:ℕ))+1=m := by
    have g : (∑ j : Fin m, if j=0 then (1:ℕ) else 0) = 1 := by simp
    have u (i : Fin m) : (if i=0 then (0:ℕ) else 1)+(if i=0 then 1 else 0) = 1 := by
      by_cases v : i=0 <;> simp [v]
    calc
      _ = (∑ j : Fin m, if j=0 then 0 else (1:ℕ)) +
          (∑ j : Fin m, if j=0 then (1:ℕ) else 0) := by rw [g]
      _ = m := by rw [← sum_add_distrib];simp only [u,sum_const,nsmul_eq_mul,
                    Nat.cast_id,mul_one,card_univ,Fintype.card_fin]
  simpa [cutMatrix,sides,cutBad,h] using t

theorem cut_matrix_rows (x : GameLetter m) (hx : cutBad x) :
    cutRow (cutMatrix m) x ≤ 3 := by
  let S : Finset (GameLetter m) := {(true,0),(false,x.2),(true,x.2)}
  have d : (univ.filter fun y => cutMatrix m (sides x y)) ⊆ S := by
    intro y u
    have v := (mem_filter.mp u).2
    by_cases w : y=(true,0)
    · simp [S,w]
    have r : x = (false,y.2) := by simpa [cutMatrix,sides,w,hx] using v
    have b : y.2 = x.2 := by rw [r]
    obtain ⟨i,j⟩ := y
    cases i <;> simp [S,show j=x.2 from b]
  apply (card_le_card d).trans
  unfold S
  exact (card_insert_le _ _).trans (Nat.succ_le_succ
    ((card_insert_le _ _).trans (by simp)))

theorem cut_matrix_area (m : ℕ) [NeZero m] :
    cutArea (cutMatrix m) = 2*m*m+1 := by
  rw [cut_area]
  simp only [cut_matrix_cols,sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,
    card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.sum_ite_eq']

end Matrix

/-! ### The obstruction exists at every even size from the cutoff on -/
section Sharp

variable {m : ℕ} [NeZero m]

theorem cut_matrix_density (m : ℕ) [NeZero m] :
    Paths.density (gamePrior (GameLetter m)) (cutMatrix m) =
      1/2+1/(2*(m:ℝ))^2 := by
  have pm : (0:ℝ)<m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  rw [cut_density,cut_matrix_area]
  simp only [GameLetter,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  push_cast
  field_simp

theorem cut_matrix_no (g : 3*2^a ≤ 2*m) (v : 1 ≤ a) :
    ¬ gameFree (gamePrior (GameLetter m)) (cutMatrix m)
      (1/2+1/(2*(m:ℝ))^2) a := by
  have pm : (0:ℝ)<m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  let L := 1/2+1/(2*(m:ℝ))^2
  have n : 0 < 2*(m:ℝ) := by positivity
  have p : 1/2 < L := lt_add_of_pos_right _ (by positivity)
  have w : (3:ℝ) < 2*m*L^a := by
    have q : (3:ℝ) ≤ 2*m*(1/2:ℝ)^a := by
      rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
      exact_mod_cast g
    exact lt_of_le_of_lt q (mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ p (by norm_num) (by omega : a ≠ 0)) n)
  have c : (m:ℝ) < 2*m*L := by linarith only [mul_lt_mul_of_pos_left p n]
  rw [cut_free]
  simp only [GameLetter,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_ofNat]
  rintro ⟨x,y,f,b,k⟩
  have t : y=(true,0) := by
    by_contra! z
    rw [cut_matrix_cols,if_neg z,add_zero] at k
    exact c.not_ge k
  have u : cutBad x := by simpa [cutMatrix,sides,t] using f
  exact w.not_ge (b.trans (by exact_mod_cast cut_matrix_rows x u))

theorem cut_matrix_loss (g : 3*2^a ≤ 2*m) (v : 1 ≤ a) :
    ∃ K : ℝ, 1 < K ∧ ∀ {I E : Type} [Fintype I] [DecidableEq I]
      (A : Pattern 2 I E) (U W J : Finset I) (i j : I) (C : ℝ),
        ClusterRows A U W J i j → U.card = a →
        Atomic A (gamePrior (GameLetter m)) (cutMatrix m) C →
          K^min J.card (W.card-1) ≤ (2*(m:ℝ))^2*C := by
  simpa only [GameLetter,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_ofNat] using
    game_unbounded (by positivity) (cut_matrix_density m) (cut_matrix_no g v)

end Sharp

end FormalResearch.Discrete.Paths.Fan
