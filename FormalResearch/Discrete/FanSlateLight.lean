import FormalResearch.Discrete.FanSlateMacro

/-!
# A light high column does not increase the sparse scale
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

theorem slate_light (r : ClusterRows A U W J i j) (e : Paths.density p R = 1/2)
    (h : Slate R (p 1) (p 0) M U.card W.card s y)
    (n : 1 ≤ s) (c : 1 ≤ C)
    (w : (W.card:ℝ)*(1/2)^U.card ≤ 4*C*s*(1+log C)) :
    Spread A p R (slateBill U.card M*C) := by
  obtain ⟨x,z,d,f,g,t⟩ := slate_row h
  obtain ⟨k,kt,_⟩ := slate_t h.cap
  have m := (slate_cap h.cap).2.1
  rcases le_or_gt (24*W.card*(1/2-brushCol R (p 1) z)) (1+log C) with l|l
  · have b : (1/2:ℝ)^W.card ≤ slateT M*(p 0).p z :=
      le_trans (pow_le_one₀ (by norm_num) (by norm_num))
        ((slate_weight h d).trans (mul_le_mul_of_nonneg_right kt ((p 0).nn z)))
    have j : brushCol R (p 1) y ≤ 1 := Law.mass_one _ _
    exact slate_macro r e h.cap c f g t b (.inr
      ⟨by linarith only [j,(slate_debt h d).2.2],l⟩)
  obtain ⟨b,v⟩ := slate_far h n c w d l
  by_cases o : slateOpen R (p 1) (p 0) M U.card y
  · obtain ⟨i,a,j,l'⟩ := o
    exact slate_macro r e h.cap c a j l' b (.inl h.peak)
  obtain ⟨X,Y,u,j,h',l'⟩ := slate_shared h o
  have a : 1/2 ≤ slateT M*C*(p 1).mass (fun x => X x ∧ R (sides x y)) := by
    apply le_of_mul_le_mul_left _ m
    have t := mul_nonneg (zero_le_one.trans k) (zero_le_one.trans c)
    linarith only [v,mul_le_mul_of_nonneg_left l' t]
  have z' := ridge_pair_pay r e u j h' h.peak a (by positivity) le_rfl c k b
  rw [div_self (by positivity),one_pow,mul_one] at z'
  exact spread_enlarge z' (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (zero_le_one.trans c))

end FormalResearch.Discrete.Paths.Fan
