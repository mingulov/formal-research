import FormalResearch.Discrete.FanMeasure

/-!
# Uniform simultaneous pointwise caps

For one center and d leaves the same law satisfies every atomic
marginal bound. We allow zero masses and arbitrary relations.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {d t k : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

variable {p : Law X} {q : Law Y} {R : X → Y → Prop}

theorem pay_row (h : 2 ≤ d) (hp : 0 < density p q R) (A : Query d)
    (ne : 0 < price A) (a : Cell d X Y) (x : X) :
    retained d * ((density p q R)^price A *
      ((first d p q R).p x * (row d q R x).mass (leaves A.2 a.2))) ≤
        p.p x * (block (fun _ : Fin d => q)).mass (leaves A.2 a.2) := by
  let v := (row d q R x).mass (leaves A.2 a.2)
  have vn : 0 ≤ v := Law.mass_nonneg _ _
  have g : (density p q R)^price A * weight d p q R x * v ≤
      (block (fun _ : Fin d => q)).mass (leaves A.2 a.2) := by
    rcases (weight_nn d p q R x).eq_or_lt with z|z
    · rw [← z,mul_zero,zero_mul]
      exact Law.mass_nonneg _ _
    exact (mul_le_mul_of_nonneg_right (weight_cap hp x A ne) vn).trans
      (leaf_restrict q (weight_pos hp z) A.2 a.2)
  have b := mul_le_mul_of_nonneg_right (first_cap h hp x)
    (show 0 ≤ (density p q R)^price A * v by positivity)
  have c := mul_le_mul_of_nonneg_left g (p.nn x)
  unfold v at b c
  linarith only [b,c]

theorem empty_cylinder (ν : Law (Cell d X Y)) (A : Query d) (a : Cell d X Y)
    (ne : price A = 0) : ν.mass (cylinder A a) = 1 := by
  have b : A.1 = false := by cases g : A.1 <;> simp [price,g] at ne ⊢
  have s : A.2 = ∅ := by simpa [price,b] using ne
  simp [Law.mass,cylinder,center,leaves,b,s,ν.av_const]

theorem sample_caps (h : 2 ≤ d) (hp : 0 < density p q R) :
    Caps p q R (loss d) (sample d p q R) := by
  intro A a
  rcases Nat.eq_zero_or_pos (price A) with ne|ne
  · rw [empty_cylinder _ _ _ ne,empty_cylinder _ _ _ ne,ne,pow_zero,mul_one,mul_one]
    exact loss_ge h
  rw [loss,le_inv_mul_iff₀ (retained_spec h).1,sample,draw_cylinder,prior_cylinder]
  simp only [Law.av,mul_sum]
  apply sum_le_sum
  intro x _
  by_cases z : center A.1 x a.1
  · simp only [if_pos z]
    exact pay_row h hp A ne a x
  · simp [z]

theorem single (h : 2 ≤ d) (hp : 0 < density p q R) :
    ∃ ν : Law (Cell d X Y), (∀ z, 0 < ν.p z → valid R z) ∧ Caps p q R (loss d) ν :=
  ⟨sample d p q R,sample_valid h hp,sample_caps h hp⟩

end FormalResearch.Discrete.Paths.Fan
