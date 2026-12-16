import FormalResearch.Discrete.FanDichotomyLower

/-!
# Drawing a single column inside the extension zone
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

variable {H : V → Prop}

theorem dichotomy_extend (r : ClusterRows A U W J i j)
    (hp : 0 < P) (e : Paths.density p R = P)
    (g : ∀ v, H v → clusterRich p R (clusterZone p R P W.card) P U.card v)
    (c : 1 ≤ C) (s : (P^U.card)^J.card ≤ C*finitePower (p 0) H J.card)
    (m : 0 < (p 0).mass H) : Atomic A p R (128*(2*C)) := by
  let Z := clusterZone p R P W.card
  let F := finiteDiagonal p R Z H U J
  have hi := (cluster_shared r).1
  have nb := card_pos.mpr (show U.Nonempty from ⟨i,hi⟩)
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
    exact finite_diagonal_pay hp nb le_rfl g c s T z
  exact cluster_build r v hp e


variable {v : V}

theorem dichotomy_restrict (g : clusterGood p R P b v)
    (u : (1/64)*P^b ≤ (p 0).p v) :
    clusterDegree p R (clusterZone p R P b) v = brushCol R (p 1) v := by
  apply Law.av_congr
  intro x _
  by_cases h : R (sides x v)
  · have z : clusterZone p R P b x := by
      refine le_trans u ?_
      rw [← Law.mass_single]
      apply Law.av_le
      intro y
      by_cases a : y = v
      · subst y
        simp [clusterAttach,g,h]
      simp [a]; split <;> norm_num
    rw [clusterInside,if_pos z]
  simp [clusterInside,brushMark,h]

theorem dichotomy_select (r : ClusterRows A U W J i j)
    (hp : 0 < P) (e : Paths.density p R = P) (kc : 1 ≤ K)
    (g : clusterRich p R (clusterZone p R P W.card) P U.card v)
    (u : P^U.card ≤ K*(p 0).p v) :
    Atomic A p R (128*(2*K^J.card)) := by
  have n : 0 < (p 0).p v := pos_of_mul_pos_right
    ((pow_pos hp _).trans_le u) (zero_le_one.trans kc)
  let H := fun z => z = v
  have m : 0 < (p 0).mass H := by rw [show (p 0).mass H = _ from (p 0).mass_single v]; exact n
  have s : finitePower (p 0) H J.card = ((p 0).p v)^J.card := by
    rw [finitePower,show univ.filter H = {v} by ext x; simp [H],sum_singleton]
  refine dichotomy_extend r hp e (fun w h => by change w=v at h; exact h.symm ▸ g)
    (one_le_pow₀ kc) ?_ m
  rw [s,← mul_pow]
  exact pow_le_pow_left₀ (pow_nonneg hp.le _) u _

end FormalResearch.Discrete.Paths.Fan
