import FormalResearch.Discrete.FanApertureAdjust

/-!
# The necessary width-cap score, uniformly over all multiplicities
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

def apertureScore (P : ℝ) (a b N : ℕ) := (apertureWidth P (1/2) a b : ℝ)*N*P^a

theorem aperture_necessary (hp : 0 < P) (pl : P < 1) (c : 1 ≤ C) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E)
        (U W J : Finset I) (i j : I) (N : ℕ),
        ClusterRows A U W J i j → 3 ≤ N → SpreadAt A N P C →
          apertureScore P U.card W.card N ≤ K := by
  obtain ⟨h,ε,r,_,hh,e,z,o,F⟩ := aperture_parameters hp pl c
  let K := (8*C/((P+h-1)*ε))*(C^2*r/P)
  refine ⟨max 1 (5*K),le_max_left _ _,?_⟩
  intro I E _ _ A U W J i j N s cap v
  let m := N/3
  have mp : 1 ≤ m := by unfold m; omega
  let _ : NeZero m := ⟨by omega⟩
  obtain ⟨f,d,t⟩ := F m
  have w : SpreadAt A (3*m) P C := by
    intro V _ q
    exact v (q.trans (by unfold m; omega))
  have u := aperture_adjust s hp pl c hh e z o w t d rfl
  have k : (N:ℝ) ≤ 5*m := by exact_mod_cast (show N ≤ 5*m by unfold m; omega)
  refine le_trans ?_ (le_max_right _ _)
  unfold apertureScore K
  linarith only [u,mul_le_mul_of_nonneg_right k
    (show 0 ≤ (apertureWidth P (1/2) U.card W.card:ℝ)*P^U.card by positivity)]

theorem aperture_column (hp : 0 < P) (e : Paths.density p R = P)
    (size : Fintype.card V ≤ n) (na : 1 ≤ a) (nt : 1 ≤ k)
    (u : (a:ℝ)*n*P^b ≤ K) :
    ∃ v : V, P-1/(k*(a:ℝ)) ≤ brushCol R (p 1) v ∧
      P ≤ (1+1/(k*(a:ℝ)))*brushCol R (p 1) v ∧
      P^b ≤ (1+9*k*K/P)*(p 0).p v := by
  obtain ⟨v,_,w,z,_,q,_⟩ := spread_hub hp e size
    (show 1 ≤ k*a by exact Nat.mul_pos nt na)
  rw [Nat.cast_mul] at w z q
  refine ⟨v,w,z,?_⟩
  have pn := (p 0).nn v
  rw [add_mul,one_mul,div_mul_eq_mul_div]
  refine le_trans ?_ (le_add_of_nonneg_left pn)
  rw [le_div_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left q (pow_nonneg hp.le b),
    mul_le_mul_of_nonneg_right u (show 0 ≤ 9*(k:ℝ)*(p 0).p v by positivity)]

end FormalResearch.Discrete.Paths.Fan
