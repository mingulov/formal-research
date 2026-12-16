import FormalResearch.Discrete.FanGameWitness

/-!
# Rescaling a single late atom removes multiplicity at a bounded score
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {M L t : ℕ}

theorem game_rescale (hp : 0 < P) (m : 1 ≤ M) (k : 1 ≤ K)
    (l : 9*K*M/P < L) (y : L ≤ b) (w : (b:ℝ)*P^a ≤ K) :
    ∃ j : ℕ, 1 ≤ j ∧ (b:ℝ) ≤ 2*j*L ∧ 9*j*M*P^a ≤ P := by
  have z := zero_lt_one.trans_le k
  have n : (0:ℝ) < L := (by positivity : 0 < 9*K*M/P).trans l
  have nl : 1 ≤ L := Nat.cast_pos.mp n
  let j := b/L
  have d : 1 ≤ j := (Nat.le_div_iff_mul_le nl).mpr (by simpa)
  have p : b < (j+1)*L := (Nat.div_lt_iff_lt_mul nl).mp (Nat.lt_succ_self j)
  have q : (j+1)*L ≤ 2*j*L := Nat.mul_le_mul_right _ (by omega)
  have r : (j:ℝ)*L ≤ b := by exact_mod_cast Nat.div_mul_le_self b L
  refine ⟨j,d,by exact_mod_cast p.le.trans q,?_⟩
  apply le_of_mul_le_mul_right _ n
  rw [div_lt_iff₀ hp] at l
  have v := (mul_le_mul_of_nonneg_right r (pow_nonneg hp.le a)).trans w
  linarith only [l,mul_le_mul_of_nonneg_right v (Nat.cast_nonneg (α:=ℝ) M)]

theorem game_low (hp : 0 < P) (pl : P < 1) (m : 1 ≤ M) (k : 1 ≤ K) (t : ℕ) :
    ∃ C : ℝ, ∀ {I E : Type} [Fintype I] [DecidableEq I] (A : Pattern 2 I E)
      (U W J : Finset I) (i j : I), ClusterRows A U W J i j →
      (U.card = 1 → J.card ≤ t) → (W.card:ℝ)*P^U.card ≤ K → SpreadAt A M P C := by
  obtain ⟨L,l⟩ := exists_nat_gt (9*K*M/P)
  let F := exp ((2*(L:ℝ)+1)*(2*M)+t+1)
  refine ⟨max F (exp (6*L)),?_⟩
  intro I E _ _ A U W J i j r d w V _ size p R e
  rcases le_total W.card L with b|b
  · have g : (W.card:ℝ) ≤ L := by exact_mod_cast b
    exact spread_enlarge (spread_short r hp pl e size g (Nat.cast_nonneg t)
      (fun u => by exact_mod_cast d u)) (le_max_left _ _)
  obtain ⟨j,n,v,s⟩ := game_rescale hp m k l b w
  obtain ⟨y,_,_,u,_,a,_⟩ := spread_hub hp e size n
  have c := le_of_mul_le_mul_left (s.trans a) (by positivity)
  refine spread_enlarge (spread_column r hp e (by positivity) le_rfl u
    (by simpa using c) ?_) (le_max_right _ _)
  have h : (U.card:ℝ)+W.card+1 ≤ 3*W.card := by
    exact_mod_cast (show U.card+W.card+1 ≤ 3*W.card by
      have := r.size; have := card_pos.mpr (show U.Nonempty from ⟨i,(cluster_shared r).1⟩);omega)
  rw [mul_zero,add_zero,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  linarith only [h,v]

end FormalResearch.Discrete.Paths.Fan
