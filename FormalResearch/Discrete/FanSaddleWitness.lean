import FormalResearch.Discrete.FanSaddleClass

/-!
# One positive relation with a gap-scaled mixed price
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
theorem saddle_witness (r : ClusterRows A U W J i j)
    (t : 0 < U.card) (b : L = gaugeIndex W.card) (p : 0 < D)
    (u : D*(2*P+m*Q-1)=U.card*(1-2*P))
    (j' : 2*(U.card+(m+1)*D) ≤ L)
    (e' : g=2*P+m*Q-1) (gp : 0 < g) (gl : g*L ≤ L)
    (h : 0 < P) (q : 0 < Q) (e : P+m*Q<1) :
    ∃ p : Fin 2 → Law (CuspLetter m), (∀ i v, 0 < (p i).p v) ∧
      Paths.density p (cuspRel m)=1/2 ∧
      ∀ C, Atomic A p (cuspRel m) C →
        saddleMix m U.card J.card L P Q ≤ ridgeLoss m U.card (D*g)*C := by
  have a : (0:ℝ) < U.card := by exact_mod_cast t
  have bp : (1:ℝ) ≤ W.card :=
    by exact_mod_cast (show 1 ≤ W.card from card_pos.mpr ⟨_,(cluster_shared r).2⟩)
  obtain ⟨l,m',_⟩ := gauge_index bp
  rw [← b] at l m'
  have lp := zero_lt_one.trans_le l
  have i : 0 < 1-P-m*Q := by linarith only [e]
  have n : 1-P-m*Q+P+m*Q=1 := by ring
  obtain ⟨x,y,z,f,g,o,w,k,d,v⟩ := ridge_inputs t l p u j'
  let p := sides (cuspLaw m x y z f g o w) (cuspLaw m (1-P-m*Q) P Q i h q n)
  have c : Paths.density p (cuspRel m) = 1/2 := by rw [ridge_density,k]
  refine ⟨p,?_,c,?_⟩
  · intro j z
    fin_cases j
    · exact cusp_pos (o:=n) (f:=i) (g:=h) (h':=q) z
    exact cusp_pos (o:=w) (f:=f) (g:=g) (h':=o) z
  intro C G
  have b' : ∀ t, brushCol (cuspRel m) (p 1) (cuspCold m t) ≤ x+z := by
    intro t
    rcases t with _|i
    · change brushCol (cuspRel m) (cuspLaw m x y z f g o w) none ≤ _
      rw [cusp_residual]
      exact le_add_of_nonneg_right o.le
    exact (cusp_normal (o:=w) (f:=f) (g:=g) (h':=o) i).le
  have a' := ridge_cover (P:=P) (Q:=Q) (z:=z) r c G b' rfl (fun _ => rfl) (fun _ => rfl)
  unfold saddleMix
  rw [← e']
  refine ridge_floor (by positivity) h q (mul_pos gp lp) o (zero_le_one.trans (cap_ge_one G))
    (by rw [← d];ring) ?_ (by positivity) a'
  apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos gp lp).le gl U.card)
    (by positivity))
  refine cusp_decay l (by positivity) v.le (by positivity) ?_
  have s : L*(1+log W.card) = W.card := by
    rw [b,gaugeIndex]
    exact div_mul_cancel₀ _ (by have := log_nonneg bp;positivity)
  rw [div_mul_cancel₀ _ a.ne']
  linarith only [s,mul_le_mul_of_nonneg_left (log_le_log lp m') lp.le,lp]

end FormalResearch.Discrete.Paths.Fan
