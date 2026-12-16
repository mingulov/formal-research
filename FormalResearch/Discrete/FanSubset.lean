import FormalResearch.Discrete.FanRectUpper

/-!
# Cylinder comparison for arbitrary local events

No probability loss in passing from individual assignments to a
union of disjoint assignments on the same coordinates.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]

variable {r : ℕ}

theorem atom_compare {X : Type} [Fintype X] (q p : Law X) {P C : ℝ}
    (cap : ∀ a, P * q.p a ≤ C * p.p a) (H : X → Prop) :
    P * q.mass H ≤ C * p.mass H := by
  simp only [Law.mass,Law.av,mul_sum]
  apply sum_le_sum
  intro x _
  by_cases h : H x <;> simp [h,cap x]

theorem event_compare (q p : Law (Assignment r I V)) {P C : ℝ}
    (T : Scope r I) (cap : ∀ a, P * q.mass (pin T a) ≤ C * p.mass (pin T a))
    (H : Assignment r I V → Prop)
    (loc : ∀ z x, pin T z x → (H x ↔ H z)) :
    P * q.mass H ≤ C * p.mass H := by
  obtain ⟨z,_⟩ := q.exists_pos
  let f := cut T z
  have inv (μ : Law (Assignment r I V)) : (μ.map f).mass H = μ.mass H := by
    rw [Law.mass_map]
    congr 1
    funext x
    exact propext (loc x _ (by intro j i hi; simp [f,cut,hi]))
  rw [← inv q,← inv p]
  apply atom_compare
  intro b
  rw [← Law.mass_single,← Law.mass_single,Law.mass_map,Law.mass_map]
  by_cases g : ∃ a, f a = b
  · obtain ⟨a,rfl⟩ := g
    have e : (fun y => f y = f a) = pin T a := by
      funext y
      apply propext
      constructor
      · intro w j i hi
        have k := congrFun (congrFun w j) i
        simpa [f,cut,hi] using k
      · intro h
        funext j i
        by_cases v : i ∈ T j
        · simp [f,cut,v,h j i v]
        · simp [f,cut,v]
    rw [e]
    exact cap a
  · push Not at g
    rw [q.mass_empty g,p.mass_empty g,mul_zero,mul_zero]

theorem fit_cover {X : Type} [Fintype X] (q : Law X) (F G : X → Prop)
    (h : ∀ x, 0 < q.p x → F x ∨ G x) :
    1 ≤ q.mass F + q.mass G := by
  rw [Law.mass,Law.mass,← Law.av_add]
  conv_lhs => rw [← q.av_const 1]
  apply av_support_le
  intro x hx
  rcases h x hx with u|u <;> simp [u] <;> split <;> norm_num

theorem prior_average (p : Fin 2 → Law V) (G : Assignment 2 I V → Prop) :
    (Paths.prior p).mass G =
      (iid I (p 1)).av (fun x => (iid I (p 0)).mass (fun y => G (sides x y))) := by
  rw [Law.mass,prior_push]
  refine Eq.trans ?_ rfl
  change (block _).av _ = _
  rw [block_push]
  apply Law.av_congr
  intro x _
  have g : ∀ z : Assignment 0 I V, (fun y => G (push y (push x z))) =
      (fun y => G (sides x y)) := by
    intro z
    funext y
    have h : push y (push x z) = sides x y := by funext j; fin_cases j <;> rfl
    rw [h]
  have e (z : Assignment 0 I V) :
      (block (fun _ : I => p 0)).mass (fun y => G (push y (push x z))) =
      (iid I (p 0)).mass (fun y => G (sides x y)) := by rw [g]; rfl
  exact (Law.av_congr _ (fun z _ => e z)).trans (Law.av_const _ _)

end FormalResearch.Discrete.Paths.Fan
