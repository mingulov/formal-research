import FormalResearch.Discrete.FanFlipDensity

/-!
# Rational slot and row perturbations

Fix the slots first, then shrink the two exceptional rows
until every intermediate test fits.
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


theorem triangular_parameters (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) (r : FlipWindow d P q) :
    ∃ u τ : ℚ, let a := exactHigh d P q τ u
      SlotRoom (P*q) u ∧ FlipRoom P (P*q) a τ u ∧ InternalSpare d P q a τ ∧
      unitTop (d-1) P q ≤ a := by
  let A := unitTop d P q
  let b := P*q
  have n := r.1
  have l := r.2.1
  have bn : 0 < b := mul_pos hp n
  have bl : b < 1 := (mul_lt_of_lt_one_right hp l).trans pl
  have z : 0 < A ∧ A+P*b < P ∧ P < A+(1-A)*b := density_room hd hp r
  obtain ⟨u,un,uk⟩ := exists_rat_btwn (lt_min (sub_pos.mpr z.2.1)
    (lt_min (half_pos bn) (half_pos (sub_pos.mpr bl))))
  obtain ⟨ut,uv⟩ := lt_min_iff.mp uk
  obtain ⟨uy,uw⟩ := lt_min_iff.mp uv
  have s : SlotRoom b u := ⟨un,by linarith only [uy],by linarith only [uw]⟩
  have f : A+P*b+u < P := by linarith only [ut]
  obtain ⟨ε,ep,w⟩ := internal_room hd hp n l
  have hδ : unitTop (d-1) P q < A := by
    apply mul_lt_mul_of_pos_left _ hp
    rw [sub_lt_sub_iff_left, show q^d = q^(d-1)*q by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d)]]
    exact mul_lt_of_lt_one_right (by positivity) l
  obtain ⟨τ,tn,j⟩ := exists_rat_btwn (lt_min (lt_min ep (half_pos (sub_pos.mpr hδ))) (lt_min (half_pos z.1)
    (lt_min (half_pos (sub_pos.mpr f)) (half_pos (sub_pos.mpr z.2.2)))))
  obtain ⟨⟨te,tδ⟩,j⟩ := (and_congr_left' lt_min_iff).mp (lt_min_iff.mp j)
  obtain ⟨ta,j⟩ := lt_min_iff.mp j
  obtain ⟨tl,th⟩ := lt_min_iff.mp j
  let a := exactHigh d P q τ u
  have k : a ≤ A := sub_le_self _ (mul_nonneg (by positivity) (escape_pos hd hp s).le)
  have e : escapeWeight d P q u ≤ 1 := by
    refine le_trans (sub_le_self _ (pow_nonneg (div_nonneg ?_ hp.le) d)) (pow_le_one₀ n.le l.le)
    show 0 ≤ b-u
    linarith only [s.1,s.2.1]
  have v : A-2*τ ≤ a := sub_le_sub_left (mul_le_of_le_one_right (by positivity) e) _
  refine ⟨u,τ,s,flip_fill hp (by linarith only [ta,v] : 0 < a) tn s ?_ ?_,w τ a te k,by linarith only [v,tδ]⟩
  · linarith only [tl,k]
  linarith only [th,v,mul_le_mul_of_nonneg_right k bn.le]

theorem flip_parameters (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) (r : FlipWindow d P q) :
    ∃ u τ : ℚ, let a := exactHigh d P q τ u
      SlotRoom (P*q) u ∧ FlipRoom P (P*q) a τ u ∧ InternalSpare d P q a τ := by
  obtain ⟨u,τ,s,b,k,_⟩ := triangular_parameters hd hp pl r
  exact ⟨u,τ,s,b,k⟩

theorem flip_redraw (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) (f : ¬FullMixed d P) :
    redrawRate d P 1 = 1 := by
  obtain ⟨q,r⟩ := room_exists hd hp pl f
  exact full_redraw hp pl r
end FormalResearch.Discrete.Paths.Fan
