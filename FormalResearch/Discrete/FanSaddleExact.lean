import FormalResearch.Discrete.FanSaddleCanonical

/-!
# One finite formula through the full transition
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

/-- The envelope is the least simultaneous bound on 1, the
ternary baseline, and all admissible mixed costs. -/
def saddleEnvelope (a b d : ℕ) :=
  sInf {C : ℝ | saddleFit (2^a-1) a b d C}

theorem saddle_exists (v : 2 ≤ a) (w : a ≤ b) (k : 1 ≤ d) :
    {C : ℝ | saddleFit (2^a-1) a b d C}.Nonempty := by
  obtain ⟨C,h⟩ := cliff_exists v w k false
  refine ⟨_,(saddle_canonical v w k rfl).1 C ?_⟩
  exact h

theorem saddle_realized (v : 2 ≤ a) (w : a ≤ b) (k : 1 ≤ d) :
    saddleFit (2^a-1) a b d (saddleEnvelope a b d) := by
  have j := saddle_exists v w k
  refine ⟨le_csInf j (fun _ h => h.1),le_csInf j (fun _ h => h.2.1),?_⟩
  intro P Q p g q b'
  exact le_csInf j (fun _ h => h.2.2 P Q p g q b')

theorem saddle_le (f : saddleFit (2^a-1) a b d C) : saddleEnvelope a b d ≤ C :=
  csInf_le (s:={D : ℝ | saddleFit (2^a-1) a b d D}) ⟨1,fun _ h => h.1⟩ f

/-- Both optimization problems agree up to constants depending only
on the short width, with one finite formula for the entire window.
No uniformity in the short width is asserted. -/
theorem saddle_exact (v : 2 ≤ a) (w : a ≤ b) (k : 1 ≤ d) (o : Bool) :
    saddleEnvelope a b d/saddleLoss a (2^a-1) ≤ cliffValue a b d o ∧
      cliffValue a b d o ≤ saddleConstant a (2^a-1)*saddleEnvelope a b d := by
  have j := saddle_canonical v w k rfl
  refine ⟨cliff_lower v w k o ?_,cliff_upper v w k o (j.2 _ (saddle_realized v w k))⟩
  intro C h
  have n : 0 < saddleLoss a (2^a-1) :=
    lt_of_lt_of_le (by norm_num : (0:ℝ)<16) (le_max_left _ _)
  rw [div_le_iff₀ n,mul_comm C]
  exact saddle_le (j.1 C h)

end FormalResearch.Discrete.Paths.Fan
