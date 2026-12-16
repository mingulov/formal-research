import FormalResearch.Discrete.FanThresholdRigidity

/-!
# Two neighborhoods and one reserve row

For a strict later-only example, split the low type into two
ordinary copies and one small reserve. The first two receive
equal allocations. The reserve will use a single exclusive letter.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]


variable {s n : ℕ} {P x y : ℝ}


variable {η : ℝ} {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {U J : Finset I}


variable {a b L : ℝ} {w : Law V} {f : V → ℝ}


variable {W A B q c u : ℝ}


variable {β γ ν : Law V} {H F : V → Prop} {S : Finset I}


variable {G : V → V → Prop} {α δ : V → ℝ}


variable {D : Pattern 2 I E} {i : I} {m : V → (I → V) → ℝ} {M C : ℝ}


variable {T K : Scope 2 I} {α₀ β₀ : Law Bool} {μ : Law (Assignment 2 I Bool)}


variable {r z Q Y : ℝ}


variable {h l b₀ : V → ℝ} {M₀ : ℝ}


variable {θ : Law V} {σ ρ : V → Law (I → V)}


variable {v y₀ τ : ℝ}


variable {η₄ τ₄ : Law (Fin 4)} {A₄ B₄ : Fin 4 → Prop}


def Room (d : ℕ) (P q a : ℝ) :=
  0 < q ∧ q < 1 ∧ 0 < a ∧ 1-a > P ∧ a+(1-a)*(P*q) = P ∧ a+P*q^d < P

theorem room_exists (hd : 2 ≤ d) (hp : 0 < P) (pl : P < 1) (f : ¬FullMixed d P) :
    ∃ q, Room d P q (universalShare P q) := by
  obtain ⟨q,qn,ql,j,m⟩ := later_strict hd hp pl f
  let a := universalShare P q
  have p := (share_factors hp pl ql.le).1
  have n : 0 < a := div_pos (by linarith only [mul_lt_mul_of_pos_left ql hp]) p
  have t : P < 1-a := by
    by_contra! h
    exact m.not_ge (add_le_add_right
      (mul_le_of_le_one_left (pow_nonneg qn.le _) ((div_le_one hp).mpr h)) _)
  refine ⟨q,qn,ql,n,t,(share_spec hp pl qn.le ql.le).2.2,?_⟩
  have u := mul_lt_mul_of_pos_left j hp
  rw [laterBranch,mul_add,mul_div_cancel₀ _ hp.ne',mul_one] at u
  exact u

theorem full_redraw (hp : 0 < P) (pl : P < 1) (g : Room d P q a) :
    redrawRate d P 1 = 1 := by
  obtain ⟨n,l,an,b,e,k⟩ := g
  have f : a*(1-P) = P*(1-a)*(1-q) := by linarith only [e]
  have z : a < P*d*(1-q) := by
    linarith only [k,mul_le_mul_of_nonneg_left (at_least_one_trial d n.le l.le).2 hp.le]
  have t : P/(1-P) ≤ d := by
    rw [div_le_iff₀ (sub_pos.mpr pl)]
    apply le_of_mul_le_mul_left _ an
    linarith only [mul_lt_mul_of_pos_right z hp,
      mul_le_mul_of_nonneg_left b.le (mul_nonneg (mul_nonneg hp.le
        (Nat.cast_nonneg d : (0:ℝ) ≤ d)) (sub_nonneg.mpr l.le)),
      congrArg (fun x : ℝ => d*x) f]
  rw [redrawRate,stepScale,min_eq_right t]
  have p := sub_pos.mpr pl
  field_simp

def spare (d : ℕ) (P q a : ℝ) :=
  min (P-(a+P*q^d)) (min ((P-a)/2) ((1-a-P)/2))

theorem spare_pos (hp : 0 < P) (g : Room d P q a) : 0 < spare d P q a := by
  obtain ⟨n,_,_,b,_,k⟩ := g
  have l := lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg hp.le (pow_nonneg n.le d))) k
  exact lt_min (sub_pos.mpr k) (lt_min (by linarith) (by linarith))
end FormalResearch.Discrete.Paths.Fan
