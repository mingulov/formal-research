import FormalResearch.Discrete.FanMesaData

/-!
# An admissible price pair even when balancing breaches the cap
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {m : ℕ} {u t s x y z g H B T N R Z F : ℝ}

theorem mesa_balance (p : 0 < u) (l : u*(m+1)=1)
    (n : 0 < g) (k : g < u) (h : 1 < y) :
    ∃ P Q : ℝ, 0 < P ∧ P < Q ∧ Q ≤ u ∧ g=2*P+m*Q-1 ∧
      (u/P=mesaBase m u y/(1+g) ∧ y*(u/Q)=u/P ∨
        u/P=2/(1+g/u) ∧ u/P ≤ y ∧ Q=u) := by
  let P := (1+g)/(2+m*y)
  have yp := zero_lt_one.trans h
  have x : 0 < P := by unfold P;positivity
  have z : P*(2+m*y)=1+g := div_mul_cancel₀ _ (by positivity)
  rcases le_or_gt (y*P) u with w|w
  · refine ⟨P,y*P,x,lt_mul_of_one_lt_left x h,w,?_,.inl ⟨?_,?_⟩⟩
    · linarith only [z]
    · unfold mesaBase P;field_simp
    field_simp
  have a : 0 < (u+g)/2 := by positivity
  have t : u/((u+g)/2) ≤ y := by
    rw [div_le_iff₀ a]
    unfold P at w
    rw [← mul_div_assoc,lt_div_iff₀ (by positivity)] at w
    linarith only [w,congrArg (fun t => t*y) l]
  refine ⟨(u+g)/2,u,a,by linarith only [k],le_rfl,?_,.inr ⟨?_,t,rfl⟩⟩
  · linarith only [l]
  field_simp

theorem mesa_test (f : saddleFit m a b d C) (h : u=(1/2)^a)
    (l : u*(m+1)=1) (n : 0 < g) (k : g < u) (i : 1 < y)
    (e : z=g*gaugeIndex b) (w : y^d=z) :
    min (z^a) (min ((mesaBase m u y/(1+g))^d) ((2/(1+g/u))^d)) ≤ C := by
  have p : 0 < u := by rw [h];positivity
  obtain ⟨P,Q,r,s,t,v,j⟩ := mesa_balance p l n k i
  have a' := f.2.2 P Q r s (t.trans_eq h) (by linarith only [n,v])
  unfold saddleMix ridgeFloor at a'
  rw [← v,← e,← h] at a'
  apply le_trans _ a'
  refine le_min (min_le_left _ _) (le_trans (min_le_right _ _) ?_)
  rcases j with ⟨l,t⟩|⟨l,t,rfl⟩
  · rw [← w,← mul_pow,t,← l,min_self]
    exact min_le_left _ _
  rw [div_self p.ne',one_pow,mul_one]
  have b := pow_le_pow_left₀ (div_pos p r).le t d
  rw [w] at b
  rw [min_eq_left b,l]
  exact min_le_right _ _

end FormalResearch.Discrete.Paths.Fan
