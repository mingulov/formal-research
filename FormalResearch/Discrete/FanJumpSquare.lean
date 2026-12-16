import FormalResearch.Discrete.FanJumpRoom

/-!
# Uniform tables with a prescribed family of star prices

Uniform means both priors are uniform on the very same n labels;
the two label partitions need not coincide.
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {N H S C T d k : ℕ}

theorem jump_square (X : Type) [Fintype X] [Nonempty X]
    (h : 1 ≤ H) (t : 1 ≤ T) (s : T ≤ S) (c : H + S = C)
    (b : (N+1)*C^2 ≤ Fintype.card X) :
    let n := (Fintype.card X:ℝ)
    let L := jumpMean n N H S C T
    ∃ R : (Fin 2 → X) → Prop, Paths.density (uniformPair X) R = L/n ∧
      0 < L/n ∧ L/n < 1 ∧ ∀ j, 2 ≤ j →
      starMass j (uniformPair X) R = min 1 (jumpCurve N H S T L j) := by
  intro n L
  have u : (H:ℝ) + S = C := by exact_mod_cast c
  have r : JumpRoom n N H S C T L :=
    (jump_room (by exact_mod_cast h) (by exact_mod_cast t) (by exact_mod_cast s)
      u (Nat.cast_nonneg N) (by unfold n; exact_mod_cast b)).1
  have g : (H:ℝ)+N*C ≤ n := by linarith only [r.mainSpace,r.pos]
  have z : (S:ℝ)+N*T ≤ n := by linarith only [r.firstSpace,r.pos]
  obtain ⟨f,a⟩ := jump_clones (N:=N) (C:=C) (H:=H) (S:=S) (T:=T) X
    (by unfold n at g; exact_mod_cast g) (by unfold n at z; exact_mod_cast z)
  have y := r.pos.trans r.small
  have v := div_pos r.pos y
  have e := jump_density a y u
  refine ⟨fun x => jumpTable N (act f x), (coarse_density _ _ _).trans e, v,
    (div_lt_one y).mpr r.small, fun j hj => ?_⟩
  rw [starMass,clone_retention (uniformPair X) f _ (v.trans_eq e.symm)]
  exact jump_curve a r e hj

theorem jump_flat {A B D M L : ℝ} (a : 0 ≤ A) (b : 0 ≤ B) (v : 0 < L)
    (l : L ≤ M) (z : 0 ≤ D) (u : 1 ≤ D*(T/M)^d) :
    min 1 (jumpCurve D A B T L d) = 1 := by
  have e : (T:ℝ)/M ≤ T/L := div_le_div_of_nonneg_left (Nat.cast_nonneg _) v l
  have g := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (div_nonneg (Nat.cast_nonneg _) (v.le.trans l)) e d) z
  exact min_eq_left ((u.trans g).trans (le_add_of_nonneg_left
    (add_nonneg (div_nonneg a v.le) (pow_nonneg (div_nonneg b v.le) _))))

end FormalResearch.Discrete.Paths.Fan
