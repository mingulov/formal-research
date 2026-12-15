import FormalResearch.Discrete.FanPrimePay

/-!
# Matching cover on the complementary probes

Pay the high rows by their center pins and the first block
by the later-only pin. For the split probe only, a second
block costs one extra full mixed pin.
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

variable {X Y : Type} [Fintype X] [Fintype Y] {r : ℕ}

variable {A : Pattern r I E} {w : Fin r → Law V} {G G' : (Fin r → V) → Prop}
variable {σ : Law (Assignment r I V)} {R' : (Fin 2 → V) → Prop}


variable {m : ℕ}


variable {I' E' : Type} [Fintype I'] [DecidableEq I'] {D' : Pattern 2 I' E'}



theorem ratio_cover_scalar {v z : ℝ} (δ : Bool) (t : 0 < d)
    (u : 1 ≤ x+y+v+z) (a : 3/16*x ≤ C*(3/96)) (b : 3/16*y ≤ C*(9/96))
    (l : (3/16:ℝ)^d*v ≤ C*(1/12)^d)
    (m : (3/16:ℝ)^(d+1)*z ≤ C*(9/96*((1/12)^d-(if δ then 0 else 1/12)^d))) :
    1 ≤ C * ratioOffer δ d := by
  have n : (0:ℝ) < (3/16:ℝ)^d := by positivity
  have e : (4/9:ℝ)^d = (1/12:ℝ)^d/(3/16:ℝ)^d := by rw [← div_pow]; norm_num
  have r : v ≤ C*(4/9)^d := by rw [e,← mul_div_assoc,le_div_iff₀ n,mul_comm]; exact l
  have s : z ≤ if δ then C/2*(4/9)^d else 0 := by
    rw [pow_succ] at m
    cases δ
    · simp only [Bool.false_eq_true,if_false,sub_self,mul_zero] at m ⊢
      exact nonpos_of_mul_nonpos_right m (by positivity)
    simp only [if_true,zero_pow t.ne',sub_zero] at m ⊢
    rw [e,← mul_div_assoc,le_div_iff₀ n]
    linarith only [m]
  cases δ <;> simp only [ratioOffer,if_true,Bool.false_eq_true,if_false] at s ⊢ <;>
    linarith only [a,b,r,s,u]

theorem ratio_cover (δ : Bool) (r : Rectangle D {i} J)
    (w : Atomic D ratioLaws (ratioRule δ) C) : 1 ≤ C * ratioOffer δ J.card := by
  obtain ⟨μ,s,u⟩ := w
  let F (y : Fin 4) := y = 0
  let H (y : Fin 4) := y = if δ then 1 else 0
  have z := three_events μ (fun z => z 1 i = 2 ∨ z 1 i = 3)
    (fun z => acceptsPin F J (z 0)) (fun z => z 1 i = 1 ∧ escapes J H F (z 0)) (by
      intro z a
      have j (k) (c : k ∈ J) : ratioHit δ (z 1 i) (z 0 k) :=
        repeated_valid (A:=D) (U:={i}) (J:=J) (fun j hj => by rw [r.2.2,if_pos hj])
          (ratioRule δ) z (s z a) k c i (mem_singleton_self _)
      by_cases t : acceptsPin F J (z 0)
      · exact Or.inr (Or.inl t)
      generalize z 1 i = e at j ⊢
      fin_cases e
      · exact False.elim (t j)
      · exact Or.inr (Or.inr ⟨rfl,j,t⟩)
      · exact Or.inl (Or.inl rfl)
      exact Or.inl (Or.inr rfl))
  have g := supported_union μ (fun z => z 1 i = 2 ∨ z 1 i = 3)
    (fun (b : Bool) z => z 1 i = (if b then 2 else 3)) (by
      rintro _ _ (h|h)
      · exact ⟨true,h⟩
      exact ⟨false,h⟩)
  simp only [Fintype.sum_bool,if_true,Bool.false_eq_true,if_false] at g
  obtain ⟨a,l,m⟩ := three_costs r (ratio_density δ) u 2 1 H F
  have b := (three_costs r (ratio_density δ) u 3 1 H F).1
  have t : ratioColumns.mass (fun y => H y ∧ F y) = if δ then 0 else 1/12 := by
    cases δ <;> norm_num +decide [H,F,Law.mass,Law.av,Fin.sum_univ_four,ratioColumns]
  have v : ratioColumns.mass H = 1/12 := by
    cases δ <;> norm_num +decide [H,Law.mass,Law.av,Fin.sum_univ_four,ratioColumns]
  change (3/16:ℝ)^(J.card+1)*_ ≤ C*(9/96*(ratioColumns.mass H ^ J.card -
    ratioColumns.mass (fun y => H y ∧ F y) ^ J.card)) at m
  rw [v,t] at m
  change (3/16:ℝ)^J.card*_ ≤ C*ratioColumns.mass F ^ J.card at l
  rw [show ratioColumns.mass F = 1/12 from (ratioColumns.mass_single 0)] at l
  exact ratio_cover_scalar δ (card_pos.mpr r.2.1)
    (z.trans (add_le_add_left (add_le_add_left g _) _)) a b l m
end FormalResearch.Discrete.Paths.Fan
