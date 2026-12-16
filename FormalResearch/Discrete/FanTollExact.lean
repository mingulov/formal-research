import FormalResearch.Discrete.FanTollOption

/-!
# The first fixed weighted obstruction at one half
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {s q : Law V} {H : Finset V} {u : ℝ} {m M : ℕ}

theorem toll_witness (v : 1 ≤ a) (hp : 0 < P) (pl : P < 1)
    (j : 1 < m*P^a) (w : 2*P-1 < P*(1/m)) :
    ∃ p : Fin 2 → Law (Option (Fin m)), Paths.density p (tollMatch m) = P ∧
      ¬ gameFree p (tollMatch m) P a := by
  have u : P^a ≤ P := by simpa using pow_le_pow_of_le_one hp.le pl.le v
  have nz : NeZero m := by
    refine ⟨?_⟩
    rintro rfl
    norm_num at j
  have n : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have b : 1/(m:ℝ) < P^a := (div_lt_iff₀ n).mpr (by rwa [mul_comm])
  obtain ⟨h,β,i,o,g,l,f,r,t,_,_⟩ := game_parameters pl u (by positivity) b w
  have p : 0 ≤ 1-h := sub_nonneg.mpr o.le
  have q : 1-h ≤ 1 := by linarith only [i,hp]
  let s := tollLaw m (1-h) p q
  let z := tollLaw m β g.le l.le
  refine ⟨sides s z,?_,?_⟩
  · refine (toll_density m p q g.le l.le).trans ?_
    rw [sub_sub_cancel]
    simpa only [← mul_div_assoc,mul_one] using t
  rintro ⟨x,y,c,_,_,a,d⟩
  change P ≤ brushCol _ s y at d
  cases y with
  | none =>
    cases x with
    | none => exact (show (none : Option (Fin m)) ≠ none from c) rfl
    | some x =>
      change _ ≤ brushRow _ z _ at a
      unfold z at a
      rw [toll_row] at a
      exact (show β+(1-β)/m < _ by simpa only [← mul_div_assoc,mul_one] using f).not_ge a
  | some y =>
    unfold s at d
    rw [toll_column_low,sub_sub_cancel] at d
    exact (show 1-h+h/m < P by simpa only [← mul_div_assoc,mul_one] using r).not_ge d

theorem toll_iff (v : 1 ≤ a) (hp : 1/2 ≤ P) (pl : P < 1) (t : P^a ≤ 1/2)
    (d : ((m-1:ℕ):ℝ)*P^a ≤ 1) (j : 1 < m*P^a) (w : 2*P-1 < P*(1/m)) :
    tollFixed a M P ↔ M ≤ m := by
  have h : 0 < P := by linarith only [hp]
  constructor
  · intro g
    by_contra! q
    obtain ⟨p,e,f⟩ := toll_witness v h pl j w
    have l : Fintype.card (Option (Fin m)) ≤ M := by
      rw [Fintype.card_option,Fintype.card_fin]
      omega
    have b := (game_instance_iff (m:=a-1) h e).mp (g l p _ e)
    rw [Nat.sub_add_cancel v] at b
    exact f b
  intro g V _ size p R e
  exact toll_upper v hp pl.le t d (by omega) p R e

theorem toll_half (v : 1 ≤ a) : tollFixed a M (1/2) ↔ M ≤ 2^a+1 := by
  have h : (1/2:ℝ)^a ≤ 1/2 := by
    simpa using pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) v
  apply toll_iff v (by norm_num) (by norm_num) h
  · rw [Nat.add_sub_cancel]
    push_cast
    rw [← mul_pow]
    norm_num
  · push_cast
    rw [add_mul,← mul_pow]
    norm_num
  push_cast
  norm_num
  positivity

end FormalResearch.Discrete.Paths.Fan
