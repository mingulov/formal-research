import FormalResearch.Discrete.FanFiniteTotal

/-!
# Price of every partial prescription in a diagonal draw
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {Z H : V → Prop}

theorem finite_diagonal_pay (hp : 0 < P) (nb : 1 ≤ b) (ab : U.card ≤ b)
    (g : ∀ v, H v → clusterRich p R Z P b v)
    (c : 1 ≤ C) (s : (P^U.card)^J.card ≤ C*finitePower (p 0) H J.card)
    (T : Scope 2 I) (z : Assignment 2 I V) :
    P^clusterBill U J T * clusterAvg (brushPinned p T z) (finiteDiagonal p R Z H U J) ≤
      2*C*finitePower (p 0) H J.card := by
  have l : (J ∩ T 0).card ≤ J.card := card_le_card inter_subset_left
  have u := finite_pin_power (pow_nonneg hp.le U.card) c s l (z 0)
  rw [clusterBill,pow_add,pow_mul,finite_diagonal_avg]
  refine le_trans ?_ (show 2*((P^U.card)^(J ∩ T 0).card * _) ≤ _ from
    (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ) ≤ 2)).trans_eq (mul_assoc _ _ _).symm)
  simp only [mul_sum]
  apply sum_le_sum
  intro v hv
  have a := finite_ray_pin hp nb ab (g v (mem_filter.mp hv).2) T z
  have d := av_nn (block (brushPinned p T z 0)) (overlap_prod_nn (finite_match_nn v) J)
  have e := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right a d)
    (pow_nonneg (pow_nonneg hp.le U.card) (J ∩ T 0).card)
  rw [finite_pinned_same] at e ⊢
  linarith only [e]

theorem finite_extend (r : ClusterRows A U W J i j)
    (hp : 0 < P) (e : Paths.density p R = P)
    (g : ∀ v, H v → clusterRich p R (clusterZone p R P W.card) P W.card v)
    (c : 1 ≤ C) (s : (P^U.card)^J.card ≤ C*finitePower (p 0) H J.card)
    (m : 0 < (p 0).mass H) : Atomic A p R (128*(2*C)) := by
  let Z := clusterZone p R P W.card
  let F := finiteDiagonal p R Z H U J
  have hi := (cluster_shared r).1
  have nb := card_pos.mpr (show W.Nonempty from ⟨i,(cluster_shared r).2⟩)
  have a : clusterAvg (fun k _ => p k) F = finitePower (p 0) H J.card :=
    finite_diagonal_full hp nb g U J
  have v : ClusterBase p R P U W J i j F (2*C) := by
    refine ⟨finite_diagonal_nn,?_,?_,fun x y => finite_diagonal_fit x y hi,
      a.symm ▸ finite_power_pos (card_pos.mpr r.nonempty) m,?_⟩
    · intro x u y h
      exact finite_diagonal_local x y u y h (fun _ _ => rfl)
    · intro x y u h
      exact finite_diagonal_local x y x u (fun _ _ => rfl)
        (fun k hk => h k (fun e => r.separate (e ▸ hk)))
    intro T z
    rw [a]
    exact finite_diagonal_pay hp nb r.size g c s T z
  exact cluster_build r v hp e

end FormalResearch.Discrete.Paths.Fan
