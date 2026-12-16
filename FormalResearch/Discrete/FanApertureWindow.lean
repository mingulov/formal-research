import FormalResearch.Discrete.FanApertureExact

/-!
# Density drift across one half: a uniform lower bound in a compact window
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {η : ℝ}

def apertureWindow (P Q : ℝ) (a b N : ℕ) := (apertureWidth P Q a b:ℝ)*N*P^a

theorem aperture_bias (n : 0 < η) (c : 1 ≤ C) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧ δ ≤ η/4 ∧ C*δ ≤ η/8 := by
  have nc := zero_lt_one.trans_le c
  let δ := min (1/4:ℝ) (min (η/4) (η/(8*C)))
  have v : δ ≤ min (η/4) (η/(8*C)) := min_le_right _ _
  have b := (le_div_iff₀ (by positivity : 0 < 8*C)).mp (v.trans (min_le_right _ _))
  exact ⟨δ,by unfold δ; positivity,min_le_left _ _,v.trans (min_le_left _ _),by linarith only [b]⟩

theorem aperture_bias_bounds (n : 0 < η) (c : 1 ≤ C) (l : η ≤ P) (u : P ≤ 1-η)
    (v : 0 < δ) (g : δ ≤ η/4) (w : C*δ ≤ η/8) :
    let h := max P (1-P)+δ
    h ≤ 1 ∧ δ ≤ P+h-1 ∧ (P ≤ 1/2+δ → C*(P+h-1) < P) ∧
      ∀ x : ℝ, 1-δ/2 ≤ x → P*(1+δ/2) ≤ h*x := by
  let h := max P (1-P)+δ
  have a : P+δ ≤ h := add_le_add_left (le_max_left _ _) _
  have b : 1-P+δ ≤ h := add_le_add_left (le_max_right _ _) _
  have k : h ≤ 1 := by
    unfold h
    rw [← le_sub_iff_add_le]
    exact max_le (by linarith) (by linarith)
  refine ⟨k,by change δ ≤ P+h-1; linarith only [b],?_,?_⟩
  · intro t
    have z : P+h-1 ≤ 3*δ := by
      unfold h
      rcases max_choice P (1-P) with y|y <;> rw [y] <;> linarith
    have p := mul_le_mul_of_nonneg_left z (zero_le_one.trans c)
    change C*(P+h-1) < P
    linarith only [p,l,w,n]
  intro x p
  have e : 0 ≤ h := by linarith
  change P*(1+δ/2) ≤ h*x
  linarith only [mul_le_mul_of_nonneg_left p e,a,
    mul_le_mul_of_nonneg_right k v.le,mul_le_mul_of_nonneg_right
      (show P ≤ 1 by linarith only [u,n]) v.le]

theorem aperture_window_required (n : 0 < η) (c : 1 ≤ C) :
    ∃ Q K : ℝ, 1/2 < Q ∧ 1 ≤ K ∧
      ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E)
        (U W J : Finset I) (i j : I) (N : ℕ) (P : ℝ),
        ClusterRows A U W J i j → 3 ≤ N → η ≤ P → P ≤ 1-η → SpreadAt A N P C →
          apertureWindow P Q U.card W.card N ≤ K := by
  obtain ⟨δ,v,sl,g,w⟩ := aperture_bias n c
  obtain ⟨r,F⟩ := aperture_tables (by linarith : 0 < 1-δ/2) (by linarith)
  let K := (8*C/(δ*(δ/2)))*(C^2*r/η)
  refine ⟨1/2+δ,max 1 (5*K),by linarith,le_max_left _ _,?_⟩
  intro I E _ _ A U W J i j N P s cap l u b
  let m := N/3
  have mp : 1 ≤ m := by unfold m; omega
  let _ : NeZero m := ⟨by omega⟩
  obtain ⟨f,z,t⟩ := F m
  have q : SpreadAt A (3*m) P C := by
    intro V _ p
    exact b (p.trans (by unfold m; omega))
  obtain ⟨hh,e,o,d⟩ := aperture_bias_bounds n c l u v g w
  have hp := n.trans_le l
  have cp := zero_lt_one.trans_le c
  have k := aperture_adjust s hp (by linarith) c hh (by positivity : 0 < δ/2)
    (v.trans_le e) o q t (d _ z) rfl
  have y := k.trans (mul_le_mul (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (mul_le_mul_of_nonneg_right e (by positivity)))
    (div_le_div_of_nonneg_left (by positivity) n l) (by positivity) (by positivity))
  have x : (N:ℝ) ≤ 5*m := by exact_mod_cast (show N ≤ 5*m by unfold m; omega)
  refine le_trans ?_ (le_max_right _ _)
  unfold apertureWindow K
  linarith only [y,mul_le_mul_of_nonneg_right x
    (show 0 ≤ (apertureWidth P (1/2+δ) U.card W.card:ℝ)*P^U.card by positivity)]

end FormalResearch.Discrete.Paths.Fan
