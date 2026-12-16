import FormalResearch.Discrete.FanRimPrice

/-!
# Every column must carry more than half the repetition price
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {v q : Law V} {B T X Y : V → Prop} {w y z : V} {M : ℕ}
variable {u t τ σ ρ ε s x : ℝ}

theorem rim_narrow (r : RimBarrier R v q M u τ α) :
    q.mass (rimLarge q u) < 3*u/2 := by
  let h := v.mass (rimLive R v q (α*τ))
  have b := rim_pressure r (h:=h) rfl
  have e := (rim_height r (h:=h) rfl).1
  have x : 0 < h-1/2 := by linarith only [e,mul_pos r.pos r.gap]
  have n := mul_pos x r.pos
  by_contra! k
  have j := mul_le_mul_of_nonneg_left k (mul_nonneg
    (by linarith only [x] : 0 ≤ h) x.le)
  have a := mul_le_mul_of_nonneg_left (rim_error r).2.2.2.1 x.le
  have c := mul_le_mul_of_nonneg_right e r.pos.le
  have d := mul_le_mul_of_nonneg_right (by linarith only [x] : 1/2 ≤ h) n.le
  linarith only [b,j,a,c,d,n,congrArg (fun t => t*τ) r.err]

theorem rim_max (r : RimBarrier R v q M u τ α) :
    ∃ z, u ≤ q.p z ∧ q.p z < 3*u/2 := by
  obtain ⟨z,a⟩ := gauge_max q r.size
  have p := zero_lt_one.trans_le (rim_error r).1
  have b : u ≤ q.p z := le_of_mul_le_mul_left (r.side.trans a) p
  refine ⟨z,b,lt_of_le_of_lt ?_ (rim_narrow r)⟩
  rw [← Law.mass_single]
  exact q.mass_le fun y e => (show y=z from e).symm ▸ b

theorem rim_floor (r : RimBarrier R v q M u τ α) (y : V) :
    u/2 ≤ q.p y := by
  obtain ⟨z,b,_⟩ := rim_max r
  by_contra! j
  have w : y ≠ z := by rintro rfl;linarith only [j,b,r.pos]
  have a (i : V) (_ : i ∈ (univ : Finset V)) :
      q.p i ≤ u + q.p i*(@ite ℝ (rimLarge q u i) (Classical.propDecidable _) 1 0) -
        u*(if i=z then 1 else 0) - (u/2)*(if i=y then 1 else 0) := by
    by_cases t : i=z
    · subst i
      rw [if_pos (show rimLarge q u z from b),if_pos rfl,if_neg w.symm]
      linarith
    rw [if_neg t]
    by_cases c : i=y
    · subst i
      rw [if_neg (show ¬rimLarge q u y by unfold rimLarge;linarith only [r.pos,j]),if_pos rfl]
      linarith only [j]
    rw [if_neg c]
    by_cases g : rimLarge q u i
    · rw [if_pos g]
      linarith only [r.pos]
    rw [if_neg g]
    unfold rimLarge at g
    linarith only [g]
  have h := sum_le_sum a
  rw [q.total,sum_sub_distrib,sum_sub_distrib,sum_add_distrib,sum_const,
    card_univ,nsmul_eq_mul,← mul_sum,← mul_sum] at h
  simp only [sum_ite_eq',mem_univ,if_true] at h
  have d := rim_narrow r
  unfold Law.mass Law.av at d
  have n : (Fintype.card V:ℝ) ≤ M := by exact_mod_cast r.size
  linarith only [d,h,r.side,mul_le_mul_of_nonneg_right n r.pos.le]

end FormalResearch.Discrete.Paths.Fan
