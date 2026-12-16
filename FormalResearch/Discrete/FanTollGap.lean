import FormalResearch.Discrete.FanTollExact

/-!
# The sharp gap between fixed and uniform targets
-/

noncomputable section
namespace FormalResearch.Discrete.Paths.Fan
open FormalResearch.Discrete.Tight Real Finset Filter
open scoped Classical Topology

variable {I E V : Type} [Fintype I] [DecidableEq I] [Fintype V]
variable {A : Pattern 2 I E} {U W J S : Finset I} {i j : I}
variable {p : Fin 2 → Law V} {R : (Fin 2 → V) → Prop} {μ : Law (Assignment 2 I V)}
variable {a b d k n : ℕ} {P Q C K α β γ δ θ h L D : ℝ}
variable {s q : Law V} {H : Finset V} {u : ℝ} {m M : ℕ}

theorem toll_three (hp : 0 < P) (p : P ≤ 1/2) (m : 3 ≤ M) :
    ¬ tollUniform a M P := by
  rintro ⟨C,g⟩
  obtain ⟨K,_,f⟩ := game_long (m:=fun _ : ℕ => a-1) (n:=fun k => a-1+k)
    (copies:=fun _ => 1) (fun _ => le_rfl) (fun _ => by omega) hp p
    ⟨C,fun k => phase_weaken (g 1 _ le_rfl (by omega)) m le_rfl⟩
  obtain ⟨k,b⟩ := exists_nat_gt (K/P^(a-1+1))
  rw [div_lt_iff₀ (by positivity)] at b
  have z : (k:ℝ) ≤ ((a-1+k:ℕ):ℝ)+1 := by
    exact_mod_cast (show k ≤ a-1+k+1 by omega)
  exact b.not_ge ((mul_le_mul_of_nonneg_right z (by positivity)).trans (f k))

theorem toll_half_uniform (v : 2 ≤ a) :
    tollUniform a M (1/2) ↔ M ≤ 2 := by
  constructor
  · intro g
    by_contra! f
    exact toll_three (by norm_num) le_rfl f g
  intro h
  refine ⟨exp (48*1),?_⟩
  intro d b n m V _ size p R e
  have t := (cluster_sizes d (a-1) b).2.1
  exact spread_atomic (spread_binary (cluster_shape n m) (by norm_num : (0:ℝ)<1/2)
    le_rfl (by norm_num [dichotomyScore]) (by intro;omega) (size.trans h) p R e)

/-- Already on three letters, every *fixed* target has a finite budget
although the worst such budget is infinite. The gap persists up to
and including 2^a+1 letters. -/
theorem toll_gap (v : 2 ≤ a) :
    (tollFixed a M (1/2) ∧ ¬ tollUniform a M (1/2)) ↔ 3 ≤ M ∧ M ≤ 2^a+1 := by
  rw [toll_half (by omega : 1 ≤ a),toll_half_uniform v]
  omega

end FormalResearch.Discrete.Paths.Fan
