import FormalResearch.Discrete.FanDichotomyEscape

/-!
# A sharp polynomial separation even at one fixed density
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {r : ℕ}

theorem dichotomy_polynomial (hd : 1 ≤ d) (r : ℕ) (hp : 0 < P) :
    ∃ C : ℝ, ∀ m, FiniteAt (clusterPattern d m (dichotomyWidth r m)) 2 P C := by
  refine (dichotomy_iff hd (fun m => (dichotomy_widths r m).1) (fun _ => hp)).mpr ?_
  rcases le_or_gt 1 (2*P) with h|h
  · exact ⟨0,fun _ => mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr h))
      (pow_nonneg hp.le _)⟩
  have t := tendsto_pow_const_mul_const_pow_of_lt_one r (by positivity) h
  obtain ⟨N,l⟩ := eventually_atTop.1 (t.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1)))
  have v (a : ℕ) : (a:ℝ)^r*(2*P)^a ≤ max 1 ((N:ℝ)^r) := by
    rcases le_total N a with u|u
    · exact le_trans (le_of_lt (l a u)) (le_max_left _ _)
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) h.le)).trans
      ((pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast u : (a:ℝ) ≤ N) r).trans
        (le_max_right _ _))
  refine ⟨max 1 ((N:ℝ)^r)/P,?_⟩
  intro m
  have y := v (m+1)
  rw [mul_pow,pow_succ P] at y
  push_cast at y
  rw [dichotomyScore,Nat.add_sub_cancel,le_div_iff₀ hp,Nat.cast_add,Nat.cast_one,
    (dichotomy_widths r m).2]
  refine le_trans ?_ y
  have g := mul_le_of_le_one_right (show 0 ≤
    ((m:ℝ)+1)^r*2^(m+1)*P^m*P by positivity) (sub_le_self 1 (by positivity : 0 ≤ 2*P))
  linarith only [g]

theorem dichotomy_polynomial_iff (hd : 1 ≤ d) (r : ℕ) :
    (∃ C : ℝ, ∀ m, FiniteAll (clusterPattern d m (dichotomyWidth r m)) 2 C) ↔ r ≤ 1 := by
  refine ⟨?_,dichotomy_binary hd⟩
  intro f
  obtain ⟨K,_,g⟩ := (dichotomy_joint hd (fun m => (dichotomy_widths r m).1)).mp f
  by_contra! v
  obtain ⟨m,b⟩ := exists_nat_gt K
  have e := g m
  rw [(dichotomy_widths r m).2] at e
  have y := le_of_mul_le_mul_right e (by positivity)
  have k := pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg m : (0:ℝ) ≤ m))
    (show 2 ≤ r by omega)
  have t := le_of_mul_le_mul_right (show ((m:ℝ)+1)*((m:ℝ)+1) ≤ K*((m:ℝ)+1) by
    rw [← sq]; exact k.trans y) (by positivity)
  linarith only [b,t]

/-- The borderline polynomial passes jointly on two letters. On three,
the single fixed density one half is already decisive. -/
theorem dichotomy_half (hd : 1 ≤ d) :
    (∃ C : ℝ, ∀ m, FiniteAll (clusterPattern d m (dichotomyWidth 1 m)) 2 C) ∧
    (∀ C : ℝ, ∀ᶠ m : ℕ in atTop,
      ¬ FiniteAt (clusterPattern d m (dichotomyWidth 1 m)) 3 (1/2) C) := by
  refine ⟨dichotomy_binary hd le_rfl,?_⟩
  intro C
  obtain ⟨δ,Q,n,l,z,q,_,w⟩ := dichotomy_window (max 1 C)
  obtain ⟨M,v⟩ := exists_nat_gt (4*max 1 C/(δ*(1/2)/2*(δ/2)))
  filter_upwards [eventually_ge_atTop M] with m hm
  intro f
  obtain ⟨s,e⟩ := dichotomy_widths 1 m
  have u := dichotomy_cost (cluster_shape hd s) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    (le_max_left _ _) n l z (w (1/2) le_rfl q.le) (phase_weaken f le_rfl (le_max_right _ _))
  obtain ⟨_,i,j⟩ := cluster_sizes d m (dichotomyWidth 1 m)
  rw [i,j] at u
  push_cast at u
  rw [e,pow_one,mul_assoc,← mul_pow,show (2:ℝ)*(1/2) = 1 by norm_num,one_pow,mul_one] at u
  linarith only [v,u,show (M:ℝ) ≤ m by exact_mod_cast hm]

end FormalResearch.Discrete.Paths.Fan
