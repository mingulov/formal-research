import FormalResearch.Discrete.FanDichotomyPayment

/-!
# A binary sampler for every relation, including zero-mass labels
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}

theorem dichotomy_heavy (r : ClusterRows A U W J i j)
    (hp : 0 < P) (e : Paths.density p R = P) (kc : 64 ≤ K) {v : V}
    (g : clusterGood p R P W.card v) (u : 1/4 ≤ (p 0).p v) :
    Atomic A p R (128*(2*K^J.card)) := by
  have pl : P ≤ 1 := e ▸ Law.mass_one (block p) R
  have a : 1 ≤ U.card := card_pos.mpr ⟨i,(cluster_shared r).1⟩
  have y : (1/64)*P^W.card ≤ (p 0).p v := by
    linarith only [pow_le_one₀ hp.le pl (n:=W.card),u]
  refine dichotomy_select r hp e (by linarith only [kc]) (v:=v) ?_ ?_
  · rw [clusterRich,dichotomy_restrict g y]
    exact overlap_relax a r.size (by norm_num) hp g
  exact (pow_le_one₀ hp.le pl).trans
    ((show (1:ℝ) ≤ 64*(1/4) by norm_num).trans
      (mul_le_mul kc u (by norm_num) (by linarith only [kc])))

theorem dichotomy_upper (r : ClusterRows A U W J i j)
    (hp : 0 < P) (kc : 64 ≤ K)
    (bound : dichotomyScore U.card W.card P ≤ K/16) :
    FiniteAt A 2 P (128*(2*K^J.card)) := by
  intro V _ size p R e
  have pl : P ≤ 1 := e ▸ Law.mass_one (block p) R
  have ha : 1 ≤ U.card := card_pos.mpr ⟨i,(cluster_shared r).1⟩
  have hb : 1 ≤ W.card := ha.trans r.size
  rcases dichotomy_labels size ((brush_means p R).2.trans e) with
    ⟨x,f,n⟩ | ⟨x,y,z,u,f,g,m⟩
  · exact dichotomy_heavy r hp e kc (dichotomy_cut_large hp f W.card) n
  by_cases good : clusterGood p R P W.card x
  · exact dichotomy_heavy r hp e kc good (by linarith only [z,u])
  have l := (brush_col (R:=R) (p 1) y).2
  have n := (p 0).nn y
  have s : (1/64)*P^W.card ≤ (p 0).p y :=
    le_of_not_ge fun w => good (dichotomy_cut_low hp pl hb n m l w)
  let Z := clusterZone p R P W.card
  have t : clusterDegree p R Z y = brushCol R (p 1) y :=
    dichotomy_restrict (dichotomy_cut_large hp g W.card) s
  have gy : clusterRich p R Z P U.card y := by
    rw [clusterRich,t]
    exact dichotomy_cut_large hp g U.card
  have kk : 1 ≤ K := by linarith only [kc]
  rcases le_total ((1/64)*P^U.card) ((p 0).p y) with w|w
  · refine dichotomy_select r hp e kk gy ?_
    linarith only [w,mul_le_mul_of_nonneg_right kc n]
  rcases l.eq_or_lt with l|l
  · have v : brushCol R (p 1) x ≤ clusterDegree p R Z x := by
      linarith only [(cluster_degree p R Z x).2.2.2,(cluster_degree p R Z y).2.1,t,l]
    have gx : clusterRich p R Z P U.card x :=
      le_trans (dichotomy_cut_low hp pl ha n m l.le w) v
    refine dichotomy_select r hp e kk gx ?_
    linarith only [pow_le_one₀ hp.le pl (n:=U.card),z,u,
      mul_le_mul_of_nonneg_right kc ((p 0).nn x)]
  have d := dichotomy_disjoint size (f.trans_le g) l
  have k := dichotomy_paid hp ha r.size n z m d good bound
  refine dichotomy_select r hp e kk gy ?_
  linarith only [k]

end FormalResearch.Discrete.Paths.Fan
