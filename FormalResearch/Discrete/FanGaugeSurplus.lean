import FormalResearch.Discrete.FanGaugeCross

/-!
# A finite surplus compensating the heaviest deficiency
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {q : Law V} {H : V → Prop} {x y z s u t w ε : ℝ} {m M : ℕ}

variable {f : V → ℝ} {v y' : V}

theorem gauge_max (q : Law V) (h : Fintype.card V ≤ M) :
    ∃ z, 1 ≤ M*q.p z := by
  have a : q.mass (fun _ => True) = 1 := by simp [Law.mass,Law.av_const]
  obtain ⟨z,_,n⟩ := spread_max h (a.symm ▸ zero_lt_one)
  exact ⟨z,a ▸ n⟩

theorem gauge_surplus (h : Fintype.card V ≤ M) (e : q.av f = 1/2)
    (l : 0 < q.p v) (g : δ = 1/2-f v) (b : 0 < δ) :
    ∃ y, y ≠ v ∧ 0 < q.p y ∧ 1/2 < f y ∧
      q.p v*δ ≤ ((M-1:ℕ):ℝ)*(q.p y*(f y-1/2)) := by
  let T := univ.erase v
  let w := fun y => q.p y*(f y-1/2)
  have a : ∑ y ∈ T, w y = q.p v*δ := by
    unfold T
    rw [sum_erase_eq_sub (mem_univ v)]
    have d : ∑ y, w y = 0 := by
      change q.av (fun y => f y - 1/2) = 0
      rw [Law.av_sub,Law.av_const,e,sub_self]
    rw [d,g]
    unfold w
    ring
  have p : T.Nonempty := by
    by_contra! n
    rw [n,sum_empty] at a
    exact (mul_pos l b).ne a
  obtain ⟨y,t,r⟩ := exists_max_image T w p
  have u := sum_le_card_nsmul T w (w y) r
  rw [a,nsmul_eq_mul] at u
  have q' := pos_of_mul_pos_right ((mul_pos l b).trans_le u) (Nat.cast_nonneg _)
  have m := pos_of_mul_pos_right q' (q.nn y)
  have d : T.card ≤ M-1 := by
    rw [show T=univ.erase v from rfl,card_erase_of_mem (mem_univ v),card_univ]
    omega
  exact ⟨y,(mem_erase.mp t).1,pos_of_mul_pos_left q' m.le,sub_pos.mp m,
    u.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast d) q'.le)⟩

theorem gauge_debt (h : Fintype.card V ≤ M) (e : q.av f = 1/2)
    (l : 1 ≤ M*q.p v) (g : δ = 1/2-f v) (b : 0 < δ) :
    ∃ y, y ≠ v ∧ 0 < q.p y ∧ 1/2 < f y ∧
      q.p v*δ ≤ ((M-1:ℕ):ℝ)*(q.p y*(f y-1/2)) ∧
      δ ≤ (M:ℝ)*(M-1:ℕ)*(q.p y*(f y-1/2)) := by
  obtain ⟨y,s,n,t,u⟩ := gauge_surplus h e
    (pos_of_mul_pos_right (zero_lt_one.trans_le l) (Nat.cast_nonneg M)) g b
  refine ⟨y,s,n,t,u,?_⟩
  linarith only [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg M),
    mul_le_mul_of_nonneg_right l b.le]

end FormalResearch.Discrete.Paths.Fan
