import FormalResearch.Discrete.PathAnchor

/-!
# Independent restricted rows

A test observing only T of the redrawn coordinates pays for precisely
T, even if it is later averaged over a random earlier assignment.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths
open FormalResearch.Discrete.Tight Real Finset
open scoped Classical

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]

def restrictLaw (p : Law X) (A : X → Prop) : Law X :=
  tilt p (fun x => if A x then 1 else 0) (by intro; split <;> simp)

theorem restrict_pos {p : Law X} {A : X → Prop} (h : 0 < p.mass A) (x : X) :
    0 < (restrictLaw p A).p x ↔ 0 < p.p x ∧ A x := by
  unfold restrictLaw
  rw [tilt_pos h]
  by_cases a : A x <;> simp [a]

theorem restrict_bound {p : Law X} {A : X → Prop} (h : 0 < p.mass A) (x : X) :
    (restrictLaw p A).p x * p.mass A ≤ p.p x := by
  unfold restrictLaw tilt
  unfold Law.mass at *
  rw [dif_pos h]
  dsimp only
  rw [div_mul_cancel₀ _ h.ne']
  by_cases a : A x <;> simp [a,p.nn]

theorem block_support {p : I → Law X} {x : I → X} (h : 0 < (block p).p x) (i : I) :
    0 < (p i).p (x i) := by
  rcases ((p i).nn (x i)).eq_or_lt with e|e
  · have z : (block p).p x = 0 := prod_eq_zero (mem_univ i) e.symm
    exact (h.ne' z).elim
  exact e

def Sees (T : Finset I) (f : (I → X) → ℝ) :=
  ∀ x y, (∀ i ∈ T, x i = y i) → f x = f y

theorem block_marginal (p q : I → Law X) {T : Finset I} {f : (I → X) → ℝ}
    (see : Sees T f) (eq : ∀ i ∈ T, p i = q i) : (block p).av f = (block q).av f := by
  obtain ⟨x,_⟩ := (block p).exists_pos
  let clip (i : I) (z : X) := if i ∈ T then z else x i
  have cmp : (fun i => (p i).map (clip i)) = (fun i => (q i).map (clip i)) := by
    funext i
    by_cases h : i ∈ T
    · rw [eq i h]
    apply Law.ext_p
    intro z
    by_cases e : x i = z <;> simp [clip,h,Law.map,e,Law.total]
  have inv (a : I → Law X) : (block a).av f =
      (block (fun i => (a i).map (clip i))).av f := by
    rw [block_map,Law.av_map]
    exact Law.av_congr _ fun u _ => see _ _ (by intro j hj; simp [act,clip,hj])
  rw [inv p,cmp,← inv q]

theorem row_budget (p : Law X) (A : I → X → Prop)
    (h : ∀ i, 0 < p.mass (A i)) (T : Finset I) {f : (I → X) → ℝ}
    (see : Sees T f) (hf : (block (fun i => restrictLaw p (A i))).Supports f) :
    Budget (block (fun _ : I => p)) (block (fun i => restrictLaw p (A i))) f
      (∑ i ∈ T, -log (p.mass (A i))) := by
  let t (i : I) := restrictLaw p (A i)
  let q (i : I) := if i ∈ T then t i else p
  let a := ∏ i ∈ T, p.mass (A i)
  have ha : 0 < a := prod_pos fun i _ => h i
  have bound (x : I → X) : (block q).p x * a ≤ (block (fun _ : I => p)).p x := by
    have e : a = ∏ i, if i ∈ T then p.mass (A i) else 1 := by
      rw [prod_ite_mem,univ_inter]
    rw [e]
    simp only [block,← prod_mul_distrib]
    apply prod_le_prod
    · intro i _
      exact mul_nonneg ((q i).nn _) (by split; exact p.mass_nonneg _; exact zero_le_one)
    intro i _
    by_cases hi : i ∈ T
    · simp only [q,hi,if_true]
      exact restrict_bound (h i) _
    simp [q,hi]
  have cmp : (block t).av f * a ≤ (block (fun _ : I => p)).av f := by
    rw [block_marginal t q see (fun i hi => by simp [q,hi]),Law.av,sum_mul]
    apply sum_le_sum
    intro x _
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (bound x) (hf.1 x)
  obtain ⟨pt,j⟩ := jensen hf
  have pt' := mul_pos pt ha
  refine ⟨pt'.trans_le cmp,?_⟩
  have l := Real.log_le_log pt' cmp
  rw [log_mul pt.ne' ha.ne'] at l
  have e : log a = ∑ i ∈ T, log (p.mass (A i)) := log_prod fun i _ => (h i).ne'
  rw [sum_neg_distrib,← e]
  exact j.trans (by linarith only [l])

end FormalResearch.Discrete.Paths
