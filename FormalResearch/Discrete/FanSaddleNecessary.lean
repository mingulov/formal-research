import FormalResearch.Discrete.FanSaddleWitness

/-!
# The entire envelope lower-bounds even correlated laws
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {v q : Law V} {B T X Y : V → Prop} {w y z : V} {M m : ℕ}
variable {u t τ σ ρ ε s x g : ℝ}

theorem saddle_needed (r : ClusterRows A U W J i j) (a : 2 ≤ U.card)
    (m' : m+1=2^U.card) (l : 1 ≤ C)
    (p : 0 < P) (h : P < Q) (q : Q ≤ (1/2)^U.card)
    (b : 1 < 2*P+m*Q) (f : FiniteAt A (m+2) (1/2) C) :
    saddleMix m U.card J.card (gaugeIndex W.card) P Q ≤ saddleLoss U.card m*C := by
  let L := gaugeIndex W.card
  let D := ridgeWidth U.card m P Q
  let g := 2*P+m*Q-1
  have t : 0 < U.card := by omega
  have w : (1/2:ℝ)^U.card ≤ 1/4 := by
    have n := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) a
    norm_num at n
    exact n
  have z : P+m*Q < 1 := by
    have k := mul_le_mul_of_nonneg_right q (by positivity : (0:ℝ) ≤ m+1)
    linarith only [h,k,cusp_power _ m']
  have bp : (1:ℝ) ≤ W.card :=
    by exact_mod_cast (show 1 ≤ W.card from card_pos.mpr ⟨_,(cluster_shared r).2⟩)
  obtain ⟨dp,gp,go,v,gl,gn,i,j⟩ := saddle_gap t (gauge_index bp).1 p
    (by linarith only [h,q,w]) b (D:=D) rfl z (g:=g) rfl
  rcases le_total (2*(U.card+(m+1)*D)) L with l'|l'
  · obtain ⟨p',_,e,k⟩ := saddle_witness r t rfl dp v l' rfl gp gn p (p.trans h) z
    exact (k C (f (by simp [CuspLetter]) p' _ e)).trans
      (mul_le_mul_of_nonneg_right (saddle_loss i j) (zero_le_one.trans l))
  have k : g*L ≤ 2*(U.card+(m+1)*(U.card:ℝ)) := by
    linarith only [mul_le_mul_of_nonneg_left l' gp.le,
      mul_le_mul_of_nonneg_right go (Nat.cast_nonneg (α:=ℝ) U.card),
      mul_le_mul_of_nonneg_left j (by positivity : (0:ℝ) ≤ m+1)]
  have b' : (2*(U.card+(m+1)*(U.card:ℝ)))^U.card ≤ saddleLoss U.card m :=
    (le_max_right (ridgeLoss m U.card U.card) _).trans (le_max_right _ _)
  exact le_trans (min_le_left _ _) ((pow_le_pow_left₀ gl.le k _).trans
    ((le_mul_of_one_le_right (by positivity) l).trans
      (mul_le_mul_of_nonneg_right b' (zero_le_one.trans l))))

theorem saddle_necessary (r : ClusterRows A U W J i j) (a : 2 ≤ U.card)
    (m' : m+1=2^U.card) (f : FiniteAt A (m+2) (1/2) C) :
    saddleFit m U.card W.card J.card (saddleLoss U.card m*C) := by
  have s : 4 ≤ 2^U.card :=
    (show 4 ≤ (2:ℕ)^2 by decide).trans (Nat.pow_le_pow_right (by decide) a)
  have k : 3 ≤ m+2 := by omega
  have n := gauge_one r (phase_weaken f k le_rfl)
  have h := gauge_required r (phase_weaken f k le_rfl)
  have j : 16*C ≤ saddleLoss U.card m*C :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans n)
  exact ⟨by linarith only [j,n],h.trans j,fun _ _ p g q b => saddle_needed r a m' n p g q b f⟩

end FormalResearch.Discrete.Paths.Fan
