import FormalResearch.Discrete.FanClusterTest

/-!
# Separating the repeated-row threshold from nearby bases
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
def clusterBound (d : ℕ) : ℝ := (1/(d:ℝ))*(1-1/(d:ℝ))^(d-1)

theorem cluster_density_pos (hd : 2 ≤ d) : 0 < 1/(d:ℝ) ∧ 1/(d:ℝ) ≤ 1/2 := by
  have a : (2:ℝ) ≤ d := by exact_mod_cast hd
  exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) a⟩

/-- There is room between the critical base and the enlarged sector.
The small surplus is spent on strictly increasing the high degree. -/
theorem cluster_margin (hd : 2 ≤ d) (hp : 0 < P) (pl : P ≤ 1/2)
    (n : 0 < δ) (l : δ ≤ 1/16) :
    ∃ h Q ε : ℝ, h = 1-P+δ*P ∧ 0 < h ∧ h ≤ 1 ∧
      0 < Q ∧ Q < 1 ∧ P*(1-P)^(d-1) < Q^d ∧
      0 < ε ∧ ε ≤ δ ∧ (Q*(1+ε))^d ≤ P*h^(d-1) := by
  let h := 1-P+δ*P
  have u : 0 < 1-P := by linarith
  have v : 1-P < h := by unfold h; linarith only [mul_pos n hp]
  have w : h ≤ 1 := by unfold h; nlinarith only [hp,l]
  have e : P*(1-P)^(d-1) < P*h^(d-1) :=
    mul_lt_mul_of_pos_left (pow_lt_pow_left₀ v u.le (by omega)) hp
  have f : P*h^(d-1) < 1 := (mul_le_of_le_one_right hp.le
    (pow_le_one₀ (u.trans v).le w)).trans_lt (by linarith)
  have t : 0 < P*(1-P)^(d-1) := by positivity
  obtain ⟨Z,_,nz,_,eq,_⟩ := overlap_root (show 1 ≤ d by omega) (t.trans e) f
  obtain ⟨Q,_,nq,lq,k,_⟩ := overlap_root (show 1 ≤ d by omega)
    (show 0 < (P*(1-P)^(d-1)+P*h^(d-1))/2 by linarith only [t,e])
    (by linarith only [e,f])
  have lt : Q < Z := lt_of_not_ge fun g => by
    have y := pow_le_pow_left₀ nz.le g d
    linarith only [e,eq,k,y]
  let ε := min δ ((Z-Q)/Q)
  have ne : 0 < ε := lt_min n (div_pos (sub_pos.mpr lt) nq)
  have r : ε*Q ≤ Z-Q := (le_div_iff₀ nq).mp (min_le_right _ _)
  refine ⟨h,Q,ε,rfl,u.trans v,w,nq,lq,by linarith only [e,k],ne,min_le_left _ _,?_⟩
  rw [← eq]
  exact pow_le_pow_left₀ (by positivity) (by linarith only [r]) _

end FormalResearch.Discrete.Paths.Fan
