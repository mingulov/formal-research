import FormalResearch.Discrete.FanRimSparse

/-!
# One product bound simultaneous in both widths and copies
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

theorem rim_ceiling (a : ℕ) (p : 1 ≤ b) (f : 1 ≤ d) :
    gaugeFactor a b d ≤ b := by
  have l : 1 ≤ gaugeLoad a b := le_max_left _ _
  obtain ⟨h,j,_⟩ := gauge_index l
  obtain ⟨s,n,c,e,_⟩ := gauge_split f h
  have i := zero_lt_one.trans_le n
  calc
    gaugeFactor a b d = s^d := c
    _ ≤ s^d*s := le_mul_of_one_le_right (by positivity) n
    _ = gaugeIndex (gaugeLoad a b) := e
    _ ≤ gaugeLoad a b := j
    _ ≤ b := max_le (by exact_mod_cast p)
      (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)))

theorem rim_joint (r : ClusterRows A U W J i j) (a : 2 ≤ U.card)
    (m : 2 ≤ M) (u : M*(1/2:ℝ)^U.card=1) :
    SpreadAt A M (1/2) (rimConstant U.card M * gaugeFactor U.card W.card J.card) := by
  let C := gaugeFactor U.card W.card J.card
  have d := card_pos.mpr r.nonempty
  obtain ⟨s,n,c,w⟩ := gauge_enough U.card W.card d
  have j : 1 ≤ C := by unfold C;rw [c];exact one_le_pow₀ n
  have b := rim_ceiling U.card (card_pos.mpr (show W.Nonempty from
    ⟨i,(cluster_shared r).2⟩)) d
  intro V _ size p R e
  rcases le_total (4*rimK M) s with l|l
  · refine spread_enlarge (rim_sparse r e n c m b w size u l) ?_
    unfold rimK
    rw [gauge_constant]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans j)
  obtain ⟨α,τ,i,k,g,t,x,y,f,h,o,q⟩ := rim_scales m u j l b w
  have z : (1/2:ℝ)^U.card ≤ 1/4 := by
    have u := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) a
    norm_num at u
    exact u
  have E := rim_edge e size (by positivity) z u.le g t i k
  refine spread_enlarge (rim_pay r e E j g t x y f h o q) ?_
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans j)

end FormalResearch.Discrete.Paths.Fan
