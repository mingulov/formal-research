import FormalResearch.Discrete.FanJumpGrowth

/-!
# A concrete failure of binary reduction

Two letters can realize the sharp universal price at a fixed
degree. They cannot realize even a 3/2 jump from degree two
to degree three. The larger example uses only integer blocks.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {V : Type} [Fintype V] {d k : ℕ}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {P a b : ℝ}

theorem third_loss : loss 3 ≤ 5/3 := by
  obtain ⟨x,_,a⟩ := corner_spec (by decide : 2 ≤ 3)
  have f := corner_mass (by decide : 2 ≤ 3)
  norm_num at a f
  have g : corner 3 ≤ 3/5 := by nlinarith only [a,x]
  rw [loss,← one_div,div_le_div_iff₀ (retained_spec (by decide : 2 ≤ 3)).1 (by norm_num),
    retained]
  linarith only [g,f]

theorem two_letter_jump (n : Fintype.card V ≤ 2) (hp : 0 < P) (pl : P < 1)
    (e : Paths.density p R = P) : starContrast p R 2 3 < 3/2 := by
  obtain ⟨g,_,b⟩ := jump_bound (by decide : 2 ≤ 2) (by decide : 2 ≤ 3) hp pl e
  have t := mul_le_mul ((min_le_left (Fintype.card V:ℝ) P⁻¹).trans
    (by exact_mod_cast n : (Fintype.card V:ℝ) ≤ 2)) third_loss
    (zero_le_one.trans (loss_ge (by decide : 2 ≤ 3))) (by norm_num)
  rw [show 3-2 = 1 from rfl,pow_one] at b
  apply (pow_lt_pow_iff_left₀ (zero_le_one.trans g) (by norm_num) (by decide : 3 ≠ 0)).mp
  exact (b.trans t).trans_lt (by norm_num)

theorem jump_example (V : Type) [Fintype V] [Nonempty V] (n : Fintype.card V = 500000) :
    FreeJump V 2 3 (3/2) := by
  obtain ⟨R,e,hp,pl,g⟩ := jump_square (N:=420) (H:=10) (S:=13) (C:=23) (T:=1) V
    (by decide) (by decide) (by decide) (by decide) (by rw [n]; norm_num)
  have a : starMass 2 (uniformPair V) R = 1 := by
    rw [g 2 (by decide),n]
    norm_num [jumpCurve,jumpMean,min_def]
  refine ⟨R,e.trans_gt hp,e.trans_lt pl,a,?_⟩
  rw [contrast_retained (by decide : 2 ≤ 2) (by decide : 2 ≤ 3) hp pl e,
    a,g 3 (by decide),n]
  norm_num [jumpCurve,jumpMean,min_def]

end FormalResearch.Discrete.Paths.Fan
